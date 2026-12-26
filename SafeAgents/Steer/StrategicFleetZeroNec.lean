import SafeAgents.Axiomatics.ClassicalProofsScale
import SafeAgents.Steer.StrategicFleetZero

/-!
# The characterisation of F⁰ on values at most 0 (plan task 4.5, part (A); question C14)

The steerability note says after its Proposition 7 that the aggregate F⁰, its equation (17), is
what the derivation of F gives if (sP4) is replaced by (sP4′), the neutrality of a robot of
steerability 0.  Here this is proved for functionals on lists of reals `≤ 0`, the values of the
standard steerability, with (sP5) read for fleets of one size (`not_sP5e_of_sP4'` shows that the
reading for all sizes contradicts (sP4′)).

* **One generator for all sizes** (`exists_generator`): (sP1a), (sP2a), (sP3a) and (sP4′) give one
  strictly increasing `h` on `[0, ∞)` with `h 0 = 0` such that fleets of any sizes are ordered by
  `∑_r h(−v_r)`.  The library's `pRound_sumRep` gives a generator for each size, (sP4′) makes them
  proportional (`jensen_pairs_unique`).
* **The two forms** (`fleetZeroOrAdd_iff`): with (sP5n) and (sP8) the generator is linear or
  `a (e^(r x) − 1)` with `r > 0` (`halfline_shift_forms`); so the functional is a positive multiple
  of F⁰ or of the plain sum, and both satisfy the six axioms.  The bounded generator
  `a (1 − e^(−r x))` cannot occur, because the functional takes real values.
* **The characterisation of F⁰** (`fleetZeroForm_iff`): (sP6a) excludes the sum.  With the unit
  `Φ [−1] = −1` it is F⁰ itself (`fleet0_iff`), and the two parameters are determined by the
  functional (`fleetZeroForm_unique`).

Status [proved in Lean, standard axioms only].  The continuity part of (sP2a) follows from the other
axioms on `(−∞, 0]`, as it does on all reals (`Trial/Steer/StrategicFleetZeroCont.lean`).
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ}

/-! ### One generator for all sizes -/

/-- the negatives of values `≥ 0` are values `≤ 0`.

* `l`: the list (implicit)
* `hl`: its entries are at least 0

The result is `ValuesIn (Iic 0)` for the list of the negatives. -/
theorem valuesIn_neg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    ValuesIn (Iic 0) (l.map fun x => -x) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact mem_Iic.2 (neg_nonpos.2 (hl x hx))

/-- **Robots of steerability 0 are neutral in any number**, for the functional read on the
negatives.

* `Φ`: the fleet functional (implicit)
* `h4`: (sP4′) on `(−∞, 0]`
* `l`: a list of values `≥ 0` (implicit)
* `hne`: it is not empty
* `hl`: its entries are at least 0
* `k`: the number of robots added

The result is that `Φ` has the same value on the negatives of `l` with `k` zeros added and on those
of `l`. -/
theorem neg_append_zeros (h4 : AxiomSP4' (Iic 0) Φ) {l : List ℝ} (hne : l ≠ [])
    (hl : ∀ x ∈ l, 0 ≤ x) (k : ℕ) :
    Φ ((l ++ List.replicate k 0).map fun x => -x) = Φ (l.map fun x => -x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, List.map_append, List.map_singleton, neg_zero,
      h4 (mem_Iic.2 le_rfl) _ (by simp [hne]) (valuesIn_neg fun x hx => ?_), ih]
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · rw [List.eq_of_mem_replicate hx]

/-- **One generator for all sizes**: a fleet functional on values `≤ 0` with (sP1a), (sP2a), (sP3a)
and (sP4′) orders the fleets, of any sizes, by `∑_r h(−v_r)` for one strictly increasing function
`h` on `[0, ∞)`; a larger sum is a smaller aggregate.

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1a) on `(−∞, 0]`
* `h2`: (sP2a) on `(−∞, 0]`
* `h3`: (sP3a) on `(−∞, 0]`
* `h4`: (sP4′) on `(−∞, 0]`

The result is the existence of `h` with `h 0 = 0` and that property, stated for the lists `l`, `l'`
of the negatives of the values. -/
theorem exists_generator (h1 : AxiomSP1a (Iic 0) Φ) (h2 : AxiomSP2a (Iic 0) Φ)
    (h3 : AxiomSP3a (Iic 0) Φ) (h4 : AxiomSP4' (Iic 0) Φ) :
    ∃ h : ℝ → ℝ, StrictMonoOn h (Ici 0) ∧ h 0 = 0 ∧ ∀ l l' : List ℝ, l ≠ [] → l' ≠ [] →
      (∀ x ∈ l, 0 ≤ x) → (∀ x ∈ l', 0 ≤ x) →
      (Φ (l'.map fun x => -x) < Φ (l.map fun x => -x) ↔ (l.map h).sum < (l'.map h).sum) := by
  set Ψ : Multiset ℝ → ℝ := fun m => -Φ (m.map fun x => -x).toList with hΨdef
  have hΨ : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → Ψ (l : Multiset ℝ) = -Φ (l.map fun x => -x) := by
    intro l hl
    have hp : (l.map fun x => -x).Perm (Multiset.map (fun x => -x) (l : Multiset ℝ)).toList := by
      rw [Multiset.map_coe]
      exact (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)).symm
    exact congrArg Neg.neg (h1 _ _ (valuesIn_neg hl) hp).symm
  have hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Ψ (x ::ₘ r) < Ψ (y ::ₘ r) := by
    intro r x y hr hx hxy
    obtain ⟨l, rfl⟩ := Quot.exists_rep r
    change ∀ z ∈ l, 0 ≤ z at hr
    change Ψ (x ::ₘ (l : Multiset ℝ)) < Ψ (y ::ₘ (l : Multiset ℝ))
    rw [Multiset.cons_coe, Multiset.cons_coe, hΨ _ (List.forall_mem_cons.2 ⟨hx, hr⟩),
      hΨ _ (List.forall_mem_cons.2 ⟨hx.trans hxy.le, hr⟩)]
    exact neg_lt_neg (h2.1 [] (l.map fun x => -x) (-y) (-x)
      (fun z hz => absurd hz List.not_mem_nil) (valuesIn_neg hr)
      (mem_Iic.2 (neg_nonpos.2 (hx.trans hxy.le))) (mem_Iic.2 (neg_nonpos.2 hx))
      (neg_lt_neg hxy))
  have hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Ψ m' - Ψ m| < ε := by
    intro m _ hm ε hε
    obtain ⟨l, rfl⟩ := Quot.exists_rep m
    change ∀ z ∈ l, 0 ≤ z at hm
    obtain ⟨δ, hδ, H⟩ := h2.2 _ (valuesIn_neg hm) ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro m' _ hm' ⟨xs, ys, hxs, rfl, hn⟩
    have hp : l.Perm xs := Multiset.coe_eq_coe.1 hxs.symm
    obtain ⟨zs, hz, hzp⟩ := List.perm_comp_forall₂ hp hn
    have hys : ∀ x ∈ zs, 0 ≤ x := fun x hx => hm' x (hzp.mem_iff.1 hx)
    have e : Ψ (ys : Multiset ℝ) = Ψ (zs : Multiset ℝ) :=
      congrArg Ψ (Multiset.coe_eq_coe.2 hzp.symm)
    have hnear : NearList δ (l.map fun x => -x) (zs.map fun x => -x) := by
      unfold NearList
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hz.imp fun x y hxy => ?_
      rwa [show -x - -y = -(x - y) by ring, abs_neg]
    have := H _ (valuesIn_neg hys) hnear
    change |Ψ (ys : Multiset ℝ) - Ψ (l : Multiset ℝ)| < ε
    rwa [e, hΨ _ hys, hΨ _ hm, show -Φ (zs.map fun x => -x) - -Φ (l.map fun x => -x)
      = -(Φ (zs.map fun x => -x) - Φ (l.map fun x => -x)) by ring, abs_neg]
  have hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Ψ (z ::ₘ r₁) < Ψ (z ::ₘ r₂) ↔ Ψ (z' ::ₘ r₁) < Ψ (z' ::ₘ r₂)) := by
    intro r₁ r₂ z z' hc hr₁ hr₂ hz hz'
    obtain ⟨l₁, rfl⟩ := Quot.exists_rep r₁
    obtain ⟨l₂, rfl⟩ := Quot.exists_rep r₂
    change ∀ z ∈ l₁, 0 ≤ z at hr₁
    change ∀ z ∈ l₂, 0 ≤ z at hr₂
    change Ψ (z ::ₘ (l₁ : Multiset ℝ)) < Ψ (z ::ₘ (l₂ : Multiset ℝ))
      ↔ Ψ (z' ::ₘ (l₁ : Multiset ℝ)) < Ψ (z' ::ₘ (l₂ : Multiset ℝ))
    simp only [Multiset.cons_coe]
    rw [hΨ _ (List.forall_mem_cons.2 ⟨hz, hr₁⟩), hΨ _ (List.forall_mem_cons.2 ⟨hz, hr₂⟩),
      hΨ _ (List.forall_mem_cons.2 ⟨hz', hr₁⟩), hΨ _ (List.forall_mem_cons.2 ⟨hz', hr₂⟩),
      neg_lt_neg_iff, neg_lt_neg_iff]
    exact h3 [] _ [] _ (-z) (-z') rfl (by simpa using (show l₁.length = l₂.length from hc).symm)
      (fun z hz => absurd hz List.not_mem_nil) (valuesIn_neg hr₂)
      (fun z hz => absurd hz List.not_mem_nil) (valuesIn_neg hr₁) (mem_Iic.2 (neg_nonpos.2 hz))
      (mem_Iic.2 (neg_nonpos.2 hz'))
  have hrep := fun N (hN : 3 ≤ N) => pRound_sumRep quasiArithRepSeq_holds hmono hcont hind hN
  -- padding with zeros
  have hpad : ∀ (l : List ℝ) (k : ℕ), l ≠ [] → (∀ x ∈ l, 0 ≤ x) →
      (∀ x ∈ l ++ List.replicate k 0, (0 : ℝ) ≤ x) ∧
      Ψ ((l ++ List.replicate k 0 : List ℝ) : Multiset ℝ) = Ψ (l : Multiset ℝ) := by
    intro l k hne hl
    have hl' : ∀ x ∈ l ++ List.replicate k 0, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hl x hx
      · rw [List.eq_of_mem_replicate hx]
    exact ⟨hl', by rw [hΨ _ hl', hΨ _ hl, neg_append_zeros h4 hne hl]⟩
  have hsum : ∀ (g : ℝ → ℝ) (l : List ℝ) (k : ℕ), g 0 = 0 →
      (Multiset.map g ((l ++ List.replicate k 0 : List ℝ) : Multiset ℝ)).sum = (l.map g).sum := by
    intro g l k hg
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append, List.map_replicate,
      hg, List.sum_replicate, smul_zero, add_zero]
  obtain ⟨h, hhc, hhm, hh0, hr₃⟩ := hrep 3 le_rfl
  have hh1 : 0 < h 1 := by
    have := hhm (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) one_pos
    rwa [hh0] at this
  -- the generators of all sizes are proportional
  have hprop : ∀ (N : ℕ), 3 ≤ N → ∀ g : ℝ → ℝ, ContinuousOn g (Ici 0) → StrictMonoOn g (Ici 0) →
      g 0 = 0 → (∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N →
        (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → (Ψ m < Ψ m' ↔ (m.map g).sum < (m'.map g).sum)) →
      ∃ a : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → g x = a * h x := by
    intro N hN g hgc hgm hg0 hrN
    have hpair : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → h x + h y = 2 * h z →
        g x + g y = 2 * g z := by
      intro x y z hx hy hz hxyz
      have n1 : ∀ w ∈ [x, y, (0 : ℝ)], 0 ≤ w := by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> first | assumption | exact le_rfl
      have n2 : ∀ w ∈ [z, z, (0 : ℝ)], 0 ≤ w := by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> first | assumption | exact le_rfl
      have s1 : (Multiset.map h (([x, y, 0] : List ℝ) : Multiset ℝ)).sum = h x + h y := by
        simp [hh0]
      have s2 : (Multiset.map h (([z, z, 0] : List ℝ) : Multiset ℝ)).sum = h x + h y := by
        simp [hh0]; linarith
      have e : Ψ (([x, y, 0] : List ℝ) : Multiset ℝ) = Ψ (([z, z, 0] : List ℝ) : Multiset ℝ) := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
        · have := (hr₃ _ _ rfl rfl n2 n1).1 hlt
          rw [s1, s2] at this
          exact lt_irrefl _ this
        · have := (hr₃ _ _ rfl rfl n1 n2).1 hlt
          rw [s1, s2] at this
          exact lt_irrefl _ this
      obtain ⟨p1, q1⟩ := hpad [x, y, 0] (N - 3) (List.cons_ne_nil _ _) n1
      obtain ⟨p2, q2⟩ := hpad [z, z, 0] (N - 3) (List.cons_ne_nil _ _) n2
      have c1 : Multiset.card (([x, y, 0] ++ List.replicate (N - 3) 0 : List ℝ) : Multiset ℝ)
          = N := by simp; omega
      have c2 : Multiset.card (([z, z, 0] ++ List.replicate (N - 3) 0 : List ℝ) : Multiset ℝ)
          = N := by simp; omega
      have t1 := (hrN _ _ c1 c2 p1 p2).not.1 (by rw [q1, q2, e]; exact lt_irrefl _)
      have t2 := (hrN _ _ c2 c1 p2 p1).not.1 (by rw [q1, q2, e]; exact lt_irrefl _)
      rw [hsum g _ _ hg0, hsum g _ _ hg0] at t1 t2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hg0, add_zero] at t1 t2
      linarith [not_lt.1 t1, not_lt.1 t2]
    have hg1 : 0 < g 1 := by
      have := hgm (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) one_pos
      rwa [hg0] at this
    refine ⟨g 1 / h 1, div_pos hg1 hh1, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := jensen_pairs_unique (f := h) (g := g) (γ₀ := max x 1)
      (hhc.mono Icc_subset_Ici_self) (hhm.mono Icc_subset_Ici_self) hh0
      (hgc.mono Icc_subset_Ici_self) hg0
      fun x hx y hy z hz => hpair x y z hx.1 hy.1 hz.1
    rw [ha x ⟨hx, le_max_left _ _⟩, ha 1 ⟨zero_le_one, le_max_right _ _⟩,
      mul_div_cancel_right₀ _ hh1.ne']
  refine ⟨h, hhm, hh0, fun l l' hne hne' hl hl' => ?_⟩
  obtain ⟨g, hgc, hgm, hg0, hrN⟩ := hrep (l.length + l'.length + 3) (by omega)
  obtain ⟨a, ha, hga⟩ := hprop _ (by omega) g hgc hgm hg0 hrN
  have hmul : ∀ k : List ℝ, (∀ x ∈ k, 0 ≤ x) → (k.map g).sum = a * (k.map h).sum := by
    intro k hk
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun x hx => hga x (hk x hx))
  obtain ⟨p1, q1⟩ := hpad l (l'.length + 3) hne hl
  obtain ⟨p2, q2⟩ := hpad l' (l.length + 3) hne' hl'
  have key := hrN ((l ++ List.replicate (l'.length + 3) 0 : List ℝ) : Multiset ℝ)
    ((l' ++ List.replicate (l.length + 3) 0 : List ℝ) : Multiset ℝ) (by simp; omega)
    (by simp; omega) p1 p2
  rw [q1, q2, hΨ _ hl, hΨ _ hl', neg_lt_neg_iff, hsum g _ _ hg0, hsum g _ _ hg0, hmul l hl,
    hmul l' hl', mul_lt_mul_iff_right₀ ha] at key
  exact key

/-! ### The two forms -/

/-- **The axioms with (sP4′) imply the form of F⁰ or the plain sum** (necessity in the sense of
decision 15): a fleet functional on values `≤ 0` with (sP1a), (sP2a), (sP3a), (sP4′), (sP5n) and
(sP8) is a positive multiple of `fleet0 ξ` for some `ξ > 0`, or of the sum of the values.  Status
[proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1a), anonymity
* `h2`: (sP2a), strictly increasing and continuous
* `h3`: (sP3a), independence
* `h4`: (sP4′), a robot of steerability 0 is neutral
* `h5`: (sP5n), ordinal delay invariance for fleets of one size
* `h8`: (sP8), additivity for a single robot

The result is `FleetZeroForm (Iic 0) Φ ∨ FleetAddForm (Iic 0) Φ`. -/
theorem fleetZeroOrAdd_of_axioms (h1 : AxiomSP1a (Iic 0) Φ) (h2 : AxiomSP2a (Iic 0) Φ)
    (h3 : AxiomSP3a (Iic 0) Φ) (h4 : AxiomSP4' (Iic 0) Φ) (h5 : AxiomSP5n (Iic 0) Φ)
    (h8 : AxiomSP8 (Iic 0) Φ) : FleetZeroForm (Iic 0) Φ ∨ FleetAddForm (Iic 0) Φ := by
  obtain ⟨h, hm, h0, hrep⟩ := exists_generator h1 h2 h3 h4
  -- a single robot
  obtain ⟨hκ, hone⟩ := halfline_additive_linear (fun x => -Φ [-x])
    (fun x hx y hy hxy => neg_lt_neg (h2.1 [] [] (-y) (-x)
      (fun z hz => absurd hz List.not_mem_nil) (fun z hz => absurd hz List.not_mem_nil)
      (mem_Iic.2 (neg_nonpos.2 (mem_Ici.1 hy))) (mem_Iic.2 (neg_nonpos.2 (mem_Ici.1 hx)))
      (neg_lt_neg hxy)))
    (fun x y hx hy => by
      have := h8 (-x) (mem_Iic.2 (neg_nonpos.2 hx)) (-y) (mem_Iic.2 (neg_nonpos.2 hy))
        (mem_Iic.2 (by linarith))
      change -Φ [-(x + y)] = -Φ [-x] + -Φ [-y]
      rw [neg_add, this, neg_add])
  set κ := -Φ [-1] with hκdef
  -- a fleet is worth a single robot of the same sum
  have hsingle : ∀ (l : List ℝ) (X : ℝ), l ≠ [] → (∀ x ∈ l, 0 ≤ x) → 0 ≤ X →
      (l.map h).sum = h X → Φ (l.map fun x => -x) = -(κ * X) := by
    intro l X hne hl hX e
    have hX' : ∀ x ∈ [X], 0 ≤ x := fun x hx => by rw [List.mem_singleton.1 hx]; exact hX
    have a1 := (hrep l [X] hne (List.cons_ne_nil _ _) hl hX').not.2 (by
      rw [e, List.map_singleton, List.sum_singleton]; exact lt_irrefl _)
    have a2 := (hrep [X] l (List.cons_ne_nil _ _) hne hX' hl).not.2 (by
      rw [e, List.map_singleton, List.sum_singleton]; exact lt_irrefl _)
    have e1 := le_antisymm (not_lt.1 a1) (not_lt.1 a2)
    rw [e1, List.map_singleton]
    have := hone X hX
    linarith
  -- the values of a fleet, as negatives
  have hneg : ∀ l : List ℝ, ValuesIn (Iic 0) l → (∀ x ∈ l.map fun x => -x, 0 ≤ x) ∧
      (l.map fun x => -x).map (fun x => -x) = l := by
    intro l hl
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact neg_nonneg.2 (mem_Iic.1 (hl v hv))
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun x _ => neg_neg x
  -- the shift axiom for the generator
  have H : ∀ (n : ℕ) (x y : Fin n → ℝ) (e : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 0 < e →
      (Finset.univ.sum fun i => h (x i)) < (Finset.univ.sum fun i => h (y i)) →
      (Finset.univ.sum fun i => h (x i + e)) < (Finset.univ.sum fun i => h (y i + e)) := by
    intro n x y e hx hy he hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hlt
    have hne : ∀ z : Fin n → ℝ, List.ofFn z ≠ [] := fun z hz => by
      have := congrArg List.length hz
      simp at this
      omega
    have hnn : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → ∀ w ∈ List.ofFn z, 0 ≤ w := fun z hz w hw => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
      exact hz i
    have hs : ∀ z : Fin n → ℝ, ((List.ofFn z).map h).sum = Finset.univ.sum fun i => h (z i) :=
      fun z => by rw [List.map_ofFn, List.sum_ofFn]; rfl
    have hsh : ∀ z : Fin n → ℝ, ((List.ofFn z).map fun x => -x).map (· + -e)
        = (List.ofFn fun i => z i + e).map fun x => -x := fun z => by
      rw [List.map_map, List.map_ofFn, List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp]
      ring
    rw [← hs, ← hs] at hlt
    have a := (hrep _ _ (hne x) (hne y) (hnn x hx) (hnn y hy)).2 hlt
    have hx' : ∀ i, 0 ≤ x i + e := fun i => add_nonneg (hx i) he.le
    have hy' : ∀ i, 0 ≤ y i + e := fun i => add_nonneg (hy i) he.le
    have b := h5 _ _ (-e) (neg_neg_of_pos he) (by simp) (valuesIn_neg (hnn y hy))
      (valuesIn_neg (hnn x hx)) (by rw [hsh]; exact valuesIn_neg (hnn _ hy'))
      (by rw [hsh]; exact valuesIn_neg (hnn _ hx')) a
    rw [hsh, hsh] at b
    have c := (hrep _ _ (hne fun i => x i + e) (hne fun i => y i + e) (hnn _ hx') (hnn _ hy')).1 b
    rwa [hs, hs] at c
  rcases halfline_shift_forms h hm H with ⟨a, b, ha, hf⟩ | ⟨a, b, r, ha, hr, hf⟩ |
    ⟨a, b, r, ha, hr, hf⟩
  · -- the linear generator: the plain sum
    right
    have hb : b = 0 := by have := hf 0 le_rfl; rw [h0] at this; linarith
    refine ⟨κ, hκ, fun l hne hl => ?_⟩
    obtain ⟨hnn, hll⟩ := hneg l hl
    set k := l.map fun x => -x with hk
    have hks : 0 ≤ k.sum := List.sum_nonneg hnn
    have := hsingle k k.sum (by simpa [hk] using hne) hnn hks (by
      have e : k.map h = k.map fun x => a * x := List.map_congr_left fun x hx => by
        rw [hf x (hnn x hx), hb, add_zero]
      rw [hf _ hks, hb, add_zero, e, List.sum_map_mul_left, List.map_id'])
    rw [hll] at this
    rw [this, hk, sum_map_neg_eq]
    ring
  · -- the exponential generator: F⁰
    left
    have hb : b = -a := by
      have := hf 0 le_rfl
      rw [h0, mul_zero, Real.exp_zero] at this
      linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨κ, r / Real.log 2, hκ, div_pos hr hl2, fun l hne hl => ?_⟩
    obtain ⟨hnn, hll⟩ := hneg l hl
    set k := l.map fun x => -x with hk
    set T := 1 + (k.map fun x => Real.exp (r * x) - 1).sum with hT
    have hT1 : 1 ≤ T := by
      have : 0 ≤ (k.map fun x => Real.exp (r * x) - 1).sum := by
        refine List.sum_nonneg fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg hr.le (hnn x hx)))
      linarith
    have hX : 0 ≤ 1 / r * Real.log T := mul_nonneg (one_div_pos.2 hr).le (Real.log_nonneg hT1)
    have := hsingle k (1 / r * Real.log T) (by simpa [hk] using hne) hnn hX (by
      have e1 : (k.map h).sum = a * (k.map fun x => Real.exp (r * x) - 1).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        rw [hf x (hnn x hx), hb]
        ring
      rw [e1, hf _ hX, hb, ← mul_assoc, mul_one_div_cancel hr.ne', one_mul,
        Real.exp_log (by linarith), hT]
      ring)
    rw [hll] at this
    have e2 : (l.map fun v => (2 : ℝ) ^ (-(r / Real.log 2) * v) - 1)
        = k.map fun x => Real.exp (r * x) - 1 := by
      rw [hk, List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp]
      rw [Real.rpow_def_of_pos two_pos]
      congr 2
      field_simp
    rw [this, fleet0, e2, ← hT, Real.logb]
    field_simp
  · -- the bounded generator: excluded
    exfalso
    have hb : b = a := by
      have := hf 0 le_rfl
      rw [h0, mul_zero, neg_zero, Real.exp_zero] at this
      linarith
    have hx0 : 0 ≤ Real.log 4 / r := div_nonneg (Real.log_nonneg (by norm_num)) hr.le
    have hx : h (Real.log 4 / r) = 3 / 4 * a := by
      rw [hf _ hx0, hb, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log (by norm_num)]
      ring
    set x := Real.log 4 / r
    set X := |Φ [-x, -x]| / κ + 1 with hXdef
    have hX : 0 ≤ X := by positivity
    have hlt : ([X].map h).sum < ([x, x].map h).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx]
      rw [hf X hX, hb]
      nlinarith [mul_pos ha (Real.exp_pos (-(r * X)))]
    have hlist : ∀ w ∈ [x, x], 0 ≤ w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
      rw [hw]; exact hx0
    have h' := (hrep [X] [x, x] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun w hw => by rw [List.mem_singleton.1 hw]; exact hX) hlist).2 hlt
    simp only [List.map_cons, List.map_nil] at h'
    have e := hone X hX
    have e' : κ * X = |Φ [-x, -x]| + κ := by rw [hXdef]; field_simp
    have := neg_abs_le (Φ [-x, -x])
    linarith

/-- **The axioms with (sP4′), without (sP6)**: on values `≤ 0` the functionals with (sP1a), (sP2a),
(sP3a), (sP4′), (sP5n) and (sP8) are exactly the positive multiples of `fleet0 ξ`, `ξ > 0`, and of
the sum of the values.  Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetZeroOrAdd_iff :
    (FleetZeroForm (Iic 0) Φ ∨ FleetAddForm (Iic 0) Φ) ↔
      AxiomSP1a (Iic 0) Φ ∧ AxiomSP2a (Iic 0) Φ ∧ AxiomSP3a (Iic 0) Φ ∧ AxiomSP4' (Iic 0) Φ ∧
        AxiomSP5n (Iic 0) Φ ∧ AxiomSP8 (Iic 0) Φ := by
  constructor
  · rintro (h | h)
    · obtain ⟨h1, h2, h3, h4, h5, -, h8⟩ := axioms_of_fleetZeroForm Subset.rfl h
      exact ⟨h1, h2, h3, h4, h5, h8⟩
    · exact axioms_of_fleetAddForm h
  · rintro ⟨h1, h2, h3, h4, h5, h8⟩
    exact fleetZeroOrAdd_of_axioms h1 h2 h3 h4 h5 h8

/-- **The characterisation of F⁰** (the note's equation (17) and the remark after Proposition 7;
question C14): on values `≤ 0` a fleet functional is a positive multiple of `fleet0 ξ`, for some
`ξ > 0`, iff it satisfies (sP1a) anonymity, (sP2a) monotonicity and continuity, (sP3a)
independence, (sP4′) neutrality of a robot of steerability 0, (sP5n) delay invariance for fleets of
one size, (sP6a) inequality aversion and (sP8) additivity for a single robot.  Status [proved in
Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetZeroForm_iff :
    FleetZeroForm (Iic 0) Φ ↔
      AxiomSP1a (Iic 0) Φ ∧ AxiomSP2a (Iic 0) Φ ∧ AxiomSP3a (Iic 0) Φ ∧ AxiomSP4' (Iic 0) Φ ∧
        AxiomSP5n (Iic 0) Φ ∧ AxiomSP6a (Iic 0) Φ ∧ AxiomSP8 (Iic 0) Φ := by
  constructor
  · exact axioms_of_fleetZeroForm Subset.rfl
  · rintro ⟨h1, h2, h3, h4, h5, h6, h8⟩
    refine (fleetZeroOrAdd_of_axioms h1 h2 h3 h4 h5 h8).resolve_right fun h => ?_
    exact not_sP6a_of_fleetAddForm h (x := -2) (δ := 1) one_pos (mem_Iic.2 (by norm_num))
      (mem_Iic.2 (by norm_num)) (mem_Iic.2 (by norm_num)) h6

/-- **F⁰ itself**: with the unit `Φ [−1] = −1` the factor is 1.

* `Φ`: the fleet functional (implicit)

The result is: `Φ l = fleet0 ξ l` on the non-empty lists of values `≤ 0`, for some `ξ > 0`, iff the
seven axioms of `fleetZeroForm_iff` and `Φ [−1] = −1` hold. -/
theorem fleet0_iff :
    (∃ ξ : ℝ, 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn (Iic 0) l → Φ l = fleet0 ξ l) ↔
      (AxiomSP1a (Iic 0) Φ ∧ AxiomSP2a (Iic 0) Φ ∧ AxiomSP3a (Iic 0) Φ ∧ AxiomSP4' (Iic 0) Φ ∧
        AxiomSP5n (Iic 0) Φ ∧ AxiomSP6a (Iic 0) Φ ∧ AxiomSP8 (Iic 0) Φ) ∧ Φ [-1] = -1 := by
  have hv : ValuesIn (Iic 0) [-1] := fun z hz => by
    rw [List.mem_singleton.1 hz]; exact mem_Iic.2 (by norm_num)
  rw [← fleetZeroForm_iff]
  constructor
  · rintro ⟨ξ, hξ, h⟩
    exact ⟨⟨1, ξ, one_pos, hξ, fun l hne hl => by rw [one_mul]; exact h l hne hl⟩, by
      rw [h _ (List.cons_ne_nil _ _) hv, fleet0_singleton hξ.ne']⟩
  · rintro ⟨⟨κ, ξ, -, hξ, h⟩, hu⟩
    refine ⟨ξ, hξ, fun l hne hl => ?_⟩
    rw [h _ (List.cons_ne_nil _ _) hv, fleet0_singleton hξ.ne'] at hu
    rw [h l hne hl, show κ = 1 by linarith, one_mul]

/-- **The two parameters are determined by the functional**: positive multiples of `fleet0 ξ` and
`fleet0 ξ'` that agree on the values `≤ 0` have the same factor and the same rate.  The factor is
read off a single robot, the rate off two equal robots whose value tends to `−∞`.

* `κ`, `ξ`, `κ'`, `ξ'`: the parameters of the two forms (implicit)
* `hκ`: `0 < κ`
* `hξ`, `hξ'`: the rates are positive
* `h`: the two forms agree on the non-empty lists of values `≤ 0`

The result is `κ = κ' ∧ ξ = ξ'`. -/
theorem fleetZeroForm_unique {κ ξ κ' ξ' : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) (hξ' : 0 < ξ')
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn (Iic 0) l → κ * fleet0 ξ l = κ' * fleet0 ξ' l) :
    κ = κ' ∧ ξ = ξ' := by
  have e1 := h [-1] (List.cons_ne_nil _ _) fun z hz => by
    rw [List.mem_singleton.1 hz]; exact mem_Iic.2 (by norm_num)
  rw [fleet0_singleton hξ.ne', fleet0_singleton hξ'.ne'] at e1
  have hk : κ = κ' := by linarith
  refine ⟨hk, ?_⟩
  -- two robots of steerability `−x`
  have hform : ∀ ζ : ℝ, 0 < ζ → ∀ x : ℝ, 0 ≤ x →
      fleet0 ζ [-x, -x] = -x - 1 / ζ * Real.logb 2 (2 - (2 : ℝ) ^ (-ζ * x)) := by
    intro ζ hζ x hx
    have hp : 0 < (2 : ℝ) ^ (ζ * x) := Real.rpow_pos_of_pos two_pos _
    have hle : (2 : ℝ) ^ (-ζ * x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hζ.le) hx)
    have hinv : (2 : ℝ) ^ (ζ * x) * (2 : ℝ) ^ (-ζ * x) = 1 := by
      rw [← Real.rpow_add two_pos, show ζ * x + -ζ * x = 0 by ring, Real.rpow_zero]
    have e : 1 + ([-x, -x].map fun v => (2 : ℝ) ^ (-ζ * v) - 1).sum
        = (2 : ℝ) ^ (ζ * x) * (2 - (2 : ℝ) ^ (-ζ * x)) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show -ζ * -x = ζ * x by ring, mul_sub, hinv]
      ring
    rw [fleet0, e, Real.logb_mul hp.ne' (by linarith), Real.logb_rpow two_pos (by norm_num)]
    field_simp
    ring
  have hlim : ∀ ζ : ℝ, 0 < ζ → Filter.Tendsto
      (fun x : ℝ => 1 / ζ * Real.logb 2 (2 - (2 : ℝ) ^ (-ζ * x))) Filter.atTop
      (nhds (1 / ζ * Real.logb 2 (2 - 0))) := by
    intro ζ hζ
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.logb ?_ (by norm_num))
    exact ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hζ))).const_sub _
  have heq : (fun x : ℝ => 1 / ξ * Real.logb 2 (2 - (2 : ℝ) ^ (-ξ * x)))
      =ᶠ[Filter.atTop] fun x => 1 / ξ' * Real.logb 2 (2 - (2 : ℝ) ^ (-ξ' * x)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    have e2 := h [-x, -x] (List.cons_ne_nil _ _) fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hz
      rw [hz]; exact mem_Iic.2 (neg_nonpos.2 hx)
    rw [← hk, hform ξ hξ x hx, hform ξ' hξ' x hx] at e2
    have := mul_left_cancel₀ hκ.ne' e2
    linarith
  have := tendsto_nhds_unique ((hlim ξ hξ).congr' heq) (hlim ξ' hξ')
  rw [sub_zero, Real.logb_self_eq_one one_lt_two, mul_one, mul_one] at this
  rw [one_div, one_div] at this
  exact inv_injective this

end Steerability

end SafeAgents

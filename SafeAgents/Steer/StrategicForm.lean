import SafeAgents.Steer.StrategicFleetZeroNec

/-!
# The form of one robot's prevention steerability (plan task 4.5, part (A))

Proposition 1(b) of the steerability note: a functional `S` of the capabilities of a robot's
prevention goals, all in `(0, 1]`, that satisfies (sI1) to (sI3), (sI4′), (sI5′), (sI6) and (sI7′)
is `−ζ′ log₂(1 + ∑_g (C_g^(−1/ζ′) − 1))` with `0 < ζ′ < ∞`, or `∑_g log₂ C_g` for `ζ′ = ∞`.  Here a
profile of capabilities is a list with entries in `(0, 1]`, and the axioms are required for all
such lists, as the note requires them for all goal sets.

* **The characterisation** (`prevForm_iff`, `prop1b`): the axioms (`PrevAxioms`) hold iff `S` is a
  positive multiple of `steer ζ′` or of `steerInf`; the note's bits, `S [1/2] = −1`, make the
  factor 1.  The proof is that of the fleet aggregate F⁰ (`fleetZeroOrAdd_iff`), read at the
  logarithms: a common discount factor is a shift there, and the neutral capability 1 is the
  neutral value 0.  The sum representation behind it is the one used at the count level,
  `QuasiArithRepSeq`.
* **(sI5′) is redundant** (`PrevAxioms.sI5'`): both forms have it, so it need not be assumed.  The
  note uses it to exclude exponents `≥ 1`, which the profiles with several small capabilities
  exclude as well.  The continuity of (sI2) is redundant too (`prev_continuous`,
  `Trial/Steer/StrategicFleetZeroCont.lean`).
* **(sI6) is meant for profiles of one size**: for all sizes it contradicts the other axioms
  (`PrevAxioms.not_sI6_sizes`).
* **The parameter `ζ′` is determined** by the functional (`steer_param_unique`).
* **Proposition 1(c)**: the limit form for `ζ′ → 0`, `log₂ min_g C_g`, is continuous and weakly
  increasing, (sI2′) (`steerMin_sI2weak`), and not strictly increasing (`not_sI2_steerMin`).
* **Delay** (`fleet_steer_delay_fails`): F over the standard steerabilities does not keep the order
  of two fleets under a common discount factor on all capabilities (question E14).

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {S : List ℝ → ℝ}

/-! ### The axioms -/

/-- **The axioms of Proposition 1(b)** for a functional on the lists of capabilities in `(0, 1]`,
without (sI5′).

* `S`: the steerability as a function of the list of capabilities, one for each goal

The result is the conjunction of the fields. -/
structure PrevAxioms (S : List ℝ → ℝ) : Prop where
  /-- Neutrality: the order of the list does not matter. -/
  sI1 : AxiomSP1a (Ioc 0 1) S
  /-- Monotonicity: strictly increasing in each capability and continuous. -/
  sI2 : AxiomSP2a (Ioc 0 1) S
  /-- Independence: whether one profile is worse than another of the same size, if both have the
  same capability at one place, does not depend on that capability. -/
  sI3 : AxiomSP3a (Ioc 0 1) S
  /-- Trivial Goal Invariance: a further goal of capability 1 does not change `S`. -/
  sI4' : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S (l ++ [1]) = S l
  /-- Delay Invariance: a common factor `γ` in `(0, 1)` on all capabilities keeps the order of two
  profiles of the same size. -/
  sI6 : ∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 → l.length = l'.length →
    ValuesIn (Ioc 0 1) l → ValuesIn (Ioc 0 1) l' → S l < S l' →
      S (l.map (γ * ·)) < S (l'.map (γ * ·))
  /-- Single-Goal Composition Additivity: `S [x y] = S [x] + S [y]`. -/
  sI7' : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, S [x * y] = S [x] + S [y]

/-! ### Capabilities and their logarithms -/

/-- a function that is continuous on a set maps near lists to near lists.

* `D`: the set (implicit)
* `f`: the function (implicit)
* `hf`: it is continuous on `D`
* `l`: a list
* `hl`: its values are in `D`
* `η`: the tolerance for the images (implicit)
* `hη`: `0 < η`

The result is a `δ > 0` such that the images of `l` and of every list in `D` that differs from `l`
by less than `δ` in each entry differ by less than `η` in each entry. -/
theorem exists_nearList_map {D : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f D) (l : List ℝ)
    (hl : ValuesIn D l) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l' : List ℝ, ValuesIn D l' → NearList δ l l' →
      NearList η (l.map f) (l'.map f) := by
  induction l with
  | nil =>
    refine ⟨1, one_pos, fun l' _ h => ?_⟩
    cases h
    exact List.Forall₂.nil
  | cons x l ih =>
    obtain ⟨δ, hδ, H⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨δ', hδ', H'⟩ := Metric.continuousOn_iff.1 hf x (hl x List.mem_cons_self) η hη
    refine ⟨min δ δ', lt_min hδ hδ', fun l' hl' h => ?_⟩
    cases h with
    | cons hxy h =>
      refine List.Forall₂.cons ?_ (H _ (fun z hz => hl' z (List.mem_cons_of_mem _ hz))
        (h.imp fun a b hab => hab.trans_le (min_le_left _ _)))
      have := H' _ (hl' _ List.mem_cons_self) (by
        rw [Real.dist_eq, abs_sub_comm]
        exact hxy.trans_le (min_le_right _ _))
      rwa [Real.dist_eq, abs_sub_comm] at this

/-- capabilities in `(0, 1]` have logarithms `≤ 0`.

* `l`: the list (implicit)
* `hl`: its values are in `(0, 1]`

The result is `ValuesIn (Iic 0)` for the list of the logarithms. -/
theorem valuesIn_logb {l : List ℝ} (hl : ValuesIn (Ioc 0 1) l) :
    ValuesIn (Iic 0) (l.map (Real.logb 2)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact mem_Iic.2 (Real.logb_nonpos one_lt_two (hl x hx).1.le (hl x hx).2)

/-- logarithms `≤ 0` belong to capabilities in `(0, 1]`.

* `v`: the list (implicit)
* `hv`: its values are at most 0

The result is `ValuesIn (Ioc 0 1)` for the list of the powers of 2. -/
theorem valuesIn_two_rpow {v : List ℝ} (hv : ValuesIn (Iic 0) v) :
    ValuesIn (Ioc 0 1) (v.map fun x => (2 : ℝ) ^ x) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact ⟨Real.rpow_pos_of_pos two_pos _,
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mem_Iic.1 (hv x hx))⟩

/-- the powers of 2 at the logarithms give the capabilities back.

* `l`: the list (implicit)
* `hl`: its values are positive

The result is that equation for the lists. -/
theorem map_two_rpow_logb {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) :
    (l.map (Real.logb 2)).map (fun x => (2 : ℝ) ^ x) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Real.rpow_logb two_pos (by norm_num) (hl x hx)

/-- a shift of the logarithms is a common factor on the capabilities.

* `d`: the shift
* `v`: the logarithms

The result is `2^(v + d) = 2^d · 2^v` for the lists. -/
theorem map_two_rpow_add (d : ℝ) (v : List ℝ) :
    (v.map (· + d)).map (fun x => (2 : ℝ) ^ x)
      = (v.map fun x => (2 : ℝ) ^ x).map ((2 : ℝ) ^ d * ·) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  rw [Real.rpow_add two_pos, mul_comm]

/-- **The axioms read at the logarithms** are the axioms of F⁰ on `(−∞, 0]`.

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is: `PrevAxioms S` holds iff `v ↦ S (2^v)` satisfies (sP1a), (sP2a), (sP3a), (sP4′),
(sP5n) and (sP8) on `(−∞, 0]`. -/
theorem prevAxioms_iff_log : PrevAxioms S ↔
    AxiomSP1a (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) ∧
    AxiomSP2a (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) ∧
    AxiomSP3a (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) ∧
    AxiomSP4' (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) ∧
    AxiomSP5n (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) ∧
    AxiomSP8 (Iic 0) (fun v => S (v.map fun x => (2 : ℝ) ^ x)) := by
  have hpos : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have hmem : ∀ x : ℝ, x ≤ 0 → (2 : ℝ) ^ x ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨hpos x, Real.rpow_le_one_of_one_le_of_nonpos one_le_two hx⟩
  have hlog : ∀ x ∈ Ioc (0 : ℝ) 1, Real.logb 2 x ∈ Iic (0 : ℝ) := fun x hx =>
    mem_Iic.2 (Real.logb_nonpos one_lt_two hx.1.le hx.2)
  have hinv : ∀ x ∈ Ioc (0 : ℝ) 1, (2 : ℝ) ^ Real.logb 2 x = x := fun x hx =>
    Real.rpow_logb two_pos (by norm_num) hx.1
  have hback : ∀ l : List ℝ, ValuesIn (Ioc 0 1) l →
      (l.map (Real.logb 2)).map (fun x => (2 : ℝ) ^ x) = l := fun l hl =>
    map_two_rpow_logb fun x hx => (hl x hx).1
  constructor
  · intro h
    refine ⟨fun l l' hl hp => h.sI1 _ _ (valuesIn_two_rpow hl) (hp.map _),
      ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_, fun l hl ε hε => ?_⟩,
      fun l₁ l₂ m₁ m₂ z z' e₁ e₂ h₁ h₂ h₃ h₄ hz hz' => ?_, fun _ l hne hl => ?_,
      fun l l' d hd hlen hl hl' _ _ hlt => ?_, fun x hx y hy _ => ?_⟩
    · simp only [List.map_append, List.map_cons]
      exact h.sI2.1 _ _ _ _ (valuesIn_two_rpow h₁) (valuesIn_two_rpow h₂) (hmem x hx) (hmem y hy)
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hxy)
    · obtain ⟨η, hη, H⟩ := h.sI2.2 _ (valuesIn_two_rpow hl) ε hε
      obtain ⟨δ, hδ, H'⟩ := exists_nearList_map (D := Iic 0) (f := fun x => (2 : ℝ) ^ x)
        (Real.continuous_const_rpow two_ne_zero).continuousOn l hl hη
      exact ⟨δ, hδ, fun l' hl' hn => H _ (valuesIn_two_rpow hl') (H' l' hl' hn)⟩
    · simp only [List.map_append, List.map_cons]
      exact h.sI3 _ _ _ _ _ _ (by simpa using e₁) (by simpa using e₂) (valuesIn_two_rpow h₁)
        (valuesIn_two_rpow h₂) (valuesIn_two_rpow h₃) (valuesIn_two_rpow h₄) (hmem z hz)
        (hmem z' hz')
    · simp only [List.map_append, List.map_cons, List.map_nil, Real.rpow_zero]
      exact h.sI4' _ (by simpa using hne) (valuesIn_two_rpow hl)
    · simp only [map_two_rpow_add]
      exact h.sI6 _ _ _ (hpos d) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd)
        (by simpa using hlen) (valuesIn_two_rpow hl) (valuesIn_two_rpow hl') hlt
    · simp only [List.map_cons, List.map_nil]
      rw [Real.rpow_add two_pos]
      exact h.sI7' _ (hmem x hx) _ (hmem y hy)
  · rintro ⟨h1, h2, h3, h4, h5, h8⟩
    refine ⟨fun l l' hl hp => ?_, ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_, fun l hl ε hε => ?_⟩,
      fun l₁ l₂ m₁ m₂ z z' e₁ e₂ h₁ h₂ h₃ h₄ hz hz' => ?_, fun l hne hl => ?_,
      fun l l' γ hγ hγ₁ hlen hl hl' hlt => ?_, fun x hx y hy => ?_⟩
    · have := h1 _ _ (valuesIn_logb hl) (hp.map (Real.logb 2))
      simp only at this
      rwa [hback l hl, hback l' fun x hx => hl x (hp.mem_iff.2 hx)] at this
    · have := h2.1 _ _ _ _ (valuesIn_logb h₁) (valuesIn_logb h₂) (hlog x hx) (hlog y hy)
        (Real.logb_lt_logb one_lt_two hx.1 hxy)
      simp only [List.map_append, List.map_cons] at this
      rwa [hback l₁ h₁, hback l₂ h₂, hinv x hx, hinv y hy] at this
    · obtain ⟨η, hη, H⟩ := h2.2 _ (valuesIn_logb hl) ε hε
      obtain ⟨δ, hδ, H'⟩ := exists_nearList_map (D := Ioc 0 1) (f := Real.logb 2)
        (Real.continuousOn_logb.mono fun x hx => hx.1.ne') l hl hη
      refine ⟨δ, hδ, fun l' hl' hn => ?_⟩
      have := H _ (valuesIn_logb hl') (H' l' hl' hn)
      simp only at this
      rwa [hback l hl, hback l' hl'] at this
    · have := h3 _ _ _ _ _ _ (by simpa using e₁) (by simpa using e₂) (valuesIn_logb h₁)
        (valuesIn_logb h₂) (valuesIn_logb h₃) (valuesIn_logb h₄) (hlog z hz) (hlog z' hz')
      simp only [List.map_append, List.map_cons] at this
      rwa [hback l₁ h₁, hback l₂ h₂, hback m₁ h₃, hback m₂ h₄, hinv z hz, hinv z' hz'] at this
    · have := h4 (mem_Iic.2 le_rfl) _ (by simpa using hne) (valuesIn_logb hl)
      simp only [List.map_append, List.map_cons, List.map_nil, Real.rpow_zero] at this
      rwa [hback l hl] at this
    · have e : ∀ v : List ℝ, ValuesIn (Ioc 0 1) v →
          (v.map (Real.logb 2)).map (· + Real.logb 2 γ) = (v.map (γ * ·)).map (Real.logb 2) :=
        fun v hv => by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun x hx => by
            simp only [Function.comp]
            rw [Real.logb_mul hγ.ne' (hv x hx).1.ne', add_comm]
      have hv : ∀ v : List ℝ, ValuesIn (Ioc 0 1) v → ValuesIn (Ioc 0 1) (v.map (γ * ·)) :=
        fun v hv z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
          exact ⟨mul_pos hγ (hv x hx).1,
            (mul_le_of_le_one_left (hv x hx).1.le hγ₁.le).trans (hv x hx).2⟩
      have := h5 _ _ (Real.logb 2 γ) (Real.logb_neg one_lt_two hγ hγ₁) (by simpa using hlen)
        (valuesIn_logb hl) (valuesIn_logb hl') (by rw [e l hl]; exact valuesIn_logb (hv l hl))
        (by rw [e l' hl']; exact valuesIn_logb (hv l' hl'))
        (by simp only; rwa [hback l hl, hback l' hl'])
      simp only [e l hl, e l' hl'] at this
      rwa [hback _ (hv l hl), hback _ (hv l' hl')] at this
    · have hxy : x * y ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hx.1 hy.1,
        (mul_le_of_le_one_left hy.1.le hx.2).trans hy.2⟩
      have := h8 _ (hlog x hx) _ (hlog y hy) (by
        rw [← Real.logb_mul hx.1.ne' hy.1.ne']; exact hlog _ hxy)
      simp only [List.map_cons, List.map_nil] at this
      rwa [← Real.logb_mul hx.1.ne' hy.1.ne', hinv x hx, hinv y hy, hinv _ hxy] at this

/-! ### Proposition 1(b) -/

/-- F⁰ of the logarithms is the prevention steerability with `ζ′ = 1/ξ`.

* `ζ'`: the parameter
* `l`: the capabilities (implicit)
* `hl`: they are positive

The result is `fleet0 (1/ζ') (log₂ l) = steer ζ' l`. -/
theorem fleet0_logb (ζ' : ℝ) {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) :
    fleet0 (1 / ζ') (l.map (Real.logb 2)) = steer ζ' l := by
  rw [fleet0, steer, one_div_one_div, List.map_map]
  congr 4
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp]
  rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (hl x hx),
    neg_div]

/-- the negatives of the values of a function add up to the negative of the sum.

* `f`: the function
* `l`: the list

The result is `∑ −f v = −∑ f v` over the values `v` of `l`. -/
theorem sum_map_neg_eq_neg (f : ℝ → ℝ) (l : List ℝ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  have := sum_map_neg_eq (l.map f)
  rwa [List.map_map] at this

/-- **The form of the prevention steerability** (Proposition 1(b) of the note, both directions,
without (sI5′)): a functional on lists of capabilities in `(0, 1]` satisfies the axioms iff it is a
positive multiple of `steer ζ'` for some `ζ' > 0`, or of `steerInf`.  Status [proved in Lean,
standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is that equivalence. -/
theorem prevForm_iff :
    ((∃ κ ζ' : ℝ, 0 < κ ∧ 0 < ζ' ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l →
        S l = κ * steer ζ' l) ∨
      ∃ κ : ℝ, 0 < κ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = κ * steerInf l) ↔
      PrevAxioms S := by
  have hpos : ∀ v : List ℝ, ∀ x ∈ v.map fun x => (2 : ℝ) ^ x, 0 < x := fun v x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_pos_of_pos two_pos _
  have hlogb : ∀ v : List ℝ, (v.map fun x => (2 : ℝ) ^ x).map (Real.logb 2) = v := fun v => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    exact List.map_congr_left fun x _ => Real.logb_rpow two_pos (by norm_num)
  rw [prevAxioms_iff_log, ← fleetZeroOrAdd_iff]
  constructor
  · rintro (⟨κ, ζ', hκ, hζ, h⟩ | ⟨κ, hκ, h⟩)
    · refine Or.inl ⟨κ, 1 / ζ', hκ, one_div_pos.2 hζ, fun v hne hv => ?_⟩
      beta_reduce
      rw [h _ (by simpa using hne) (valuesIn_two_rpow hv), ← fleet0_logb ζ' (hpos v), hlogb]
    · refine Or.inr ⟨κ, hκ, fun v hne hv => ?_⟩
      beta_reduce
      rw [h _ (by simpa using hne) (valuesIn_two_rpow hv), steerInf, hlogb]
  · rintro (⟨κ, ξ, hκ, hξ, h⟩ | ⟨κ, hκ, h⟩)
    · refine Or.inl ⟨κ, 1 / ξ, hκ, one_div_pos.2 hξ, fun l hne hl => ?_⟩
      have hl₀ : ∀ x ∈ l, 0 < x := fun x hx => (hl x hx).1
      have := h _ (by simpa using hne) (valuesIn_logb hl)
      beta_reduce at this
      rw [map_two_rpow_logb hl₀] at this
      rw [this, ← fleet0_logb (1 / ξ) hl₀, one_div_one_div]
    · refine Or.inr ⟨κ, hκ, fun l hne hl => ?_⟩
      have := h _ (by simpa using hne) (valuesIn_logb hl)
      beta_reduce at this
      rwa [map_two_rpow_logb fun x hx => (hl x hx).1] at this

/-- the prevention steerability of a single goal.

* `ζ'`: the parameter (implicit)
* `hζ`: `ζ' ≠ 0`
* `x`: the capability (implicit)
* `hx`: `0 < x`

The result is `steer ζ' [x] = log₂ x`. -/
theorem steer_single {ζ' : ℝ} (hζ : ζ' ≠ 0) {x : ℝ} (hx : 0 < x) :
    steer ζ' [x] = Real.logb 2 x := by
  rw [← fleet0_logb ζ' fun z hz => by rw [List.mem_singleton.1 hz]; exact hx, List.map_singleton,
    fleet0_singleton (one_div_ne_zero hζ)]

/-- **Proposition 1(b) of the note, in bits, in both directions**: with the unit `S [1/2] = −1` the
factor is 1.  Status [proved in Lean, standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is: `S` is `steer ζ'` for some `0 < ζ' < ∞`, or `steerInf`, on the non-empty lists of
capabilities in `(0, 1]`, iff it satisfies the axioms and `S [1/2] = −1`. -/
theorem prop1b :
    ((∃ ζ' : ℝ, 0 < ζ' ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = steer ζ' l) ∨
      ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S l = steerInf l) ↔
      PrevAxioms S ∧ S [1 / 2] = -1 := by
  have hv : ValuesIn (Ioc 0 1) [(1 / 2 : ℝ)] := fun z hz => by
    rw [List.mem_singleton.1 hz]
    constructor <;> norm_num
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have e₁ : ∀ ζ' : ℝ, 0 < ζ' → steer ζ' [1 / 2] = -1 := fun ζ' hζ => by
    rw [steer_single hζ.ne' (by norm_num), hlog]
  have e₂ : steerInf [1 / 2] = -1 := by
    rw [steerInf, List.map_singleton, List.sum_singleton, hlog]
  rw [← prevForm_iff]
  constructor
  · rintro (⟨ζ', hζ, h⟩ | h)
    · exact ⟨Or.inl ⟨1, ζ', one_pos, hζ, fun l hne hl => by rw [one_mul]; exact h l hne hl⟩, by
        rw [h _ (List.cons_ne_nil _ _) hv, e₁ ζ' hζ]⟩
    · exact ⟨Or.inr ⟨1, one_pos, fun l hne hl => by rw [one_mul]; exact h l hne hl⟩, by
        rw [h _ (List.cons_ne_nil _ _) hv, e₂]⟩
  · rintro ⟨⟨κ, ζ', -, hζ, h⟩ | ⟨κ, -, h⟩, hu⟩
    · rw [h _ (List.cons_ne_nil _ _) hv, e₁ ζ' hζ] at hu
      refine Or.inl ⟨ζ', hζ, fun l hne hl => ?_⟩
      rw [h l hne hl, show κ = 1 by linarith, one_mul]
    · rw [h _ (List.cons_ne_nil _ _) hv, e₂] at hu
      refine Or.inr fun l hne hl => ?_
      rw [h l hne hl, show κ = 1 by linarith, one_mul]

/-- **(sI5′) follows from the other axioms of Proposition 1(b)**: moving capability from a more to a
less attainable goal raises `S`.  Such a move raises the product of the two capabilities, so it is,
in the logarithms, a transfer followed by a rise.

* `S`: the steerability as a function of the list of capabilities (implicit)
* `h`: the axioms

The result is (sI5′), in the form of `AxiomSP6a` for the capabilities. -/
theorem PrevAxioms.sI5' (h : PrevAxioms S) : AxiomSP6a (Ioc 0 1) S := by
  have hcross : ∀ u v δ : ℝ, 0 < δ → u + δ ≤ v - δ → u * v < (u + δ) * (v - δ) := by
    intro u v δ hδ hle
    nlinarith
  rcases prevForm_iff.2 h with ⟨κ, ζ', hκ, hζ, hf⟩ | ⟨κ, hκ, hf⟩
  · set e := 1 / ζ' with he
    have he₀ : 0 < e := one_div_pos.2 hζ
    have hsep : SepForm (Ioc 0 1) S (fun _ t => κ * (-ζ' * Real.logb 2 (1 + t)))
        (fun _ x => x ^ (-1 / ζ') - 1) := fun l hne hl => by
      rw [hf l hne hl, mapIdx_const, steer]
    refine hsep.sP6a (S := Ici 0) (fun l _ hl => ?_) (fun n _ s hs t _ hst => ?_)
      fun _ _ _ u hu v hv δ hδ hle => ?_
    · rw [mapIdx_const]
      refine mem_Ici.2 (List.sum_nonneg fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hl x hx).1 (hl x hx).2
        (by rw [neg_div]; exact (neg_neg_of_pos he₀).le))
    · have h₁ : Real.logb 2 (1 + s) < Real.logb 2 (1 + t) :=
        Real.logb_lt_logb one_lt_two (by linarith [mem_Ici.1 hs]) (by linarith)
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_neg_left h₁ (neg_neg_of_pos hζ)) hκ
    · have hu₀ : 0 < u := hu.1
      have hv₀ : 0 < v := hv.1
      have ha₀ : 0 < u + δ := by linarith
      have hb₀ : 0 < v - δ := by linarith
      rw [neg_div, ← he]
      -- `p, q, r, s` are the terms of `u`, `v`, `u + δ`, `v − δ`
      have hrs : (u + δ) ^ (-e) * (v - δ) ^ (-e) < u ^ (-e) * v ^ (-e) := by
        rw [← Real.mul_rpow ha₀.le hb₀.le, ← Real.mul_rpow hu₀.le hv₀.le]
        exact Real.rpow_lt_rpow_of_neg (mul_pos hu₀ hv₀) (hcross u v δ hδ hle)
          (neg_neg_of_pos he₀)
      have hrp : (u + δ) ^ (-e) < u ^ (-e) :=
        Real.rpow_lt_rpow_of_neg hu₀ (by linarith) (neg_neg_of_pos he₀)
      have hqr : v ^ (-e) < (u + δ) ^ (-e) :=
        Real.rpow_lt_rpow_of_neg ha₀ (by linarith) (neg_neg_of_pos he₀)
      have hr₀ : 0 < (u + δ) ^ (-e) := Real.rpow_pos_of_pos ha₀ _
      have key : (u + δ) ^ (-e) * ((u + δ) ^ (-e) + (v - δ) ^ (-e))
          < (u + δ) ^ (-e) * (u ^ (-e) + v ^ (-e)) := by
        nlinarith [mul_pos (sub_pos.2 hrp) (sub_pos.2 hqr)]
      linarith [lt_of_mul_lt_mul_left key hr₀.le]
  · have hsep : SepForm (Ioc 0 1) S (fun _ t => -(κ * t)) (fun _ x => -Real.logb 2 x) :=
      fun l hne hl => by
        rw [hf l hne hl, mapIdx_const, steerInf, sum_map_neg_eq_neg]
        ring
    refine hsep.sP6a (S := univ) (fun _ _ _ => mem_univ _) (fun n _ s _ t _ hst => ?_)
      fun _ _ _ u hu v hv δ hδ hle => ?_
    · exact neg_lt_neg (mul_lt_mul_of_pos_left hst hκ)
    · have ha₀ : 0 < u + δ := by linarith [hu.1]
      have hb₀ : 0 < v - δ := by linarith [hu.1]
      have := Real.logb_lt_logb one_lt_two (mul_pos hu.1 hv.1) (hcross u v δ hδ hle)
      rw [Real.logb_mul hu.1.ne' hv.1.ne', Real.logb_mul ha₀.ne' hb₀.ne'] at this
      linarith

/-- **(sI6) holds only for profiles of one size**: with the axioms, the order of two profiles of
different sizes is not kept by every common factor, since a further goal of capability 1 is neutral
before the discount and not after it.  For `ζ' = 1`: `(4/13)` is worse than `(1/2, 1/2)`, and
`(2/13)` is better than `(1/4, 1/4)`.

* `S`: the steerability as a function of the list of capabilities (implicit)
* `h`: the axioms

The result is that (sI6) fails for profiles of any sizes. -/
theorem PrevAxioms.not_sI6_sizes (h : PrevAxioms S) :
    ¬ ∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 → l ≠ [] → l' ≠ [] → ValuesIn (Ioc 0 1) l →
      ValuesIn (Ioc 0 1) l' → S l < S l' → S (l.map (γ * ·)) < S (l'.map (γ * ·)) := by
  intro H
  obtain ⟨-, h2, -, h4, -, -⟩ := prevAxioms_iff_log.1 h
  refine not_sP5e_of_sP4' h2 h4 fun l l' d hd hne hne' hl hl' _ _ hlt => ?_
  simp only [map_two_rpow_add]
  exact H _ _ _ (Real.rpow_pos_of_pos two_pos _) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd)
    (by simpa using hne) (by simpa using hne') (valuesIn_two_rpow hl) (valuesIn_two_rpow hl') hlt

/-- **The parameter `ζ′` is determined by the functional**.

* `ζ'`, `ζ''`: two parameters (implicit)
* `hζ`, `hζ'`: they are positive
* `h`: the two forms agree on the non-empty lists of capabilities in `(0, 1]`

The result is `ζ' = ζ''`. -/
theorem steer_param_unique {ζ' ζ'' : ℝ} (hζ : 0 < ζ') (hζ' : 0 < ζ'')
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → steer ζ' l = steer ζ'' l) : ζ' = ζ'' := by
  have hpos : ∀ v : List ℝ, ∀ x ∈ v.map fun x => (2 : ℝ) ^ x, 0 < x := fun v x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_pos_of_pos two_pos _
  have hlogb : ∀ v : List ℝ, (v.map fun x => (2 : ℝ) ^ x).map (Real.logb 2) = v := fun v => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    exact List.map_congr_left fun x _ => Real.logb_rpow two_pos (by norm_num)
  have := (fleetZeroForm_unique one_pos (one_div_pos.2 hζ) (one_div_pos.2 hζ') fun v hne hv => by
    have := h _ (by simpa using hne) (valuesIn_two_rpow hv)
    rw [← fleet0_logb ζ' (hpos v), ← fleet0_logb ζ'' (hpos v), hlogb] at this
    rw [this]).2
  rw [one_div, one_div] at this
  exact inv_injective this

/-! ### Proposition 1(c): the limit form -/

/-- **The limit form is continuous and weakly increasing**, (sI2′) of the note, on the lists of
capabilities in `(0, 1]`.

The result is: raising one capability does not lower `steerMin`, and `steerMin` is continuous
(`SPContinuous`). -/
theorem steerMin_sI2weak :
    (∀ (l₁ l₂ : List ℝ) (x y : ℝ), ValuesIn (Ioc 0 1) l₁ → ValuesIn (Ioc 0 1) l₂ →
      x ∈ Ioc (0 : ℝ) 1 → y ∈ Ioc (0 : ℝ) 1 → x < y →
        steerMin (l₁ ++ x :: l₂) ≤ steerMin (l₁ ++ y :: l₂)) ∧
      SPContinuous (Ioc 0 1) steerMin := by
  have hmem : ∀ l : List ℝ, l ≠ [] → steerMinCount l ∈ l := fun l hl => minD_attained 1 l hl
  have hle : ∀ l : List ℝ, ∀ x ∈ l, steerMinCount l ≤ x := fun l => minD_le_member 1 l
  refine ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_, fun l hl ε hε => ?_⟩
  · have hv := valuesIn_append_cons.2 ⟨hx, h₁, h₂⟩
    refine Real.logb_le_logb_of_le one_lt_two (hv _ (hmem _ (by simp))).1 ?_
    have hm := hmem (l₁ ++ y :: l₂) (by simp)
    rcases List.mem_append.1 hm with h | h
    · exact hle _ _ (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact (hle _ x (by simp)).trans hxy.le
      · exact hle _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · rcases eq_or_ne l [] with rfl | hne
    · refine ⟨1, one_pos, fun l' _ h => ?_⟩
      cases h
      simpa using hε
    have hnear : ∀ (δ : ℝ) (k k' : List ℝ), k ≠ [] → NearList δ k k' →
        steerMinCount k' < steerMinCount k + δ := by
      intro δ k k' hk hn
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hmem k hk)
      obtain ⟨hlen, H⟩ := List.forall₂_iff_get.1 hn
      have h := H i hi (hlen ▸ hi)
      simp only [List.get_eq_getElem, e] at h
      have := hle k' _ (List.getElem_mem (hlen ▸ hi))
      linarith [(abs_lt.1 h).1]
    have hm₀ : 0 < steerMinCount l := (hl _ (hmem l hne)).1
    obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_logb (b := 2) hm₀.ne') ε hε
    refine ⟨δ, hδ, fun l' _ hn => ?_⟩
    have hne' : l' ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by rw [hn.length_eq, e]; rfl))
    have hn' : NearList δ l' l :=
      (hn.imp fun a b h => show |b - a| < δ by rwa [abs_sub_comm]).flip
    refine H ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hnear δ l l' hne hn, hnear δ l' l hne' hn']

/-- **The limit form is not strictly increasing** (Proposition 1(c)): it violates (sI2), because
only the least capability counts.

The result is `¬ SPIncreasing (Ioc 0 1) steerMin`, by the lists `(1/4, 1/2)` and `(1/4, 1)`. -/
theorem not_sI2_steerMin : ¬ SPIncreasing (Ioc 0 1) steerMin := by
  intro h
  have := h [1 / 4] [] (1 / 2) 1 (fun z hz => by
      rw [List.mem_singleton.1 hz]; constructor <;> norm_num)
    (fun z hz => absurd hz List.not_mem_nil) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)
  simp only [steerMin, steerMinCount, minD, List.singleton_append, List.foldl_cons,
    List.foldl_nil] at this
  norm_num at this

/-! ### Delay for the standard steerability -/

/-- **F over the standard steerabilities does not satisfy Delay Invariance** (question E14): for
`ζ′ = 1` and `ξ′ = 3`, the fleet with the capabilities `(1)` and `(2/3, 2/3)` has a larger F than
the fleet with `(4/9)` and `(1, 1)`, and after a common factor `1/2` on all capabilities a smaller
one.

The result is the conjunction of the two inequalities. -/
theorem fleet_steer_delay_fails :
    fleet 3 [steer 1 [4 / 9], steer 1 [1, 1]] < fleet 3 [steer 1 [1], steer 1 [2 / 3, 2 / 3]] ∧
      fleet 3 [steer 1 [1 / 2 * 1], steer 1 [1 / 2 * (2 / 3), 1 / 2 * (2 / 3)]]
        < fleet 3 [steer 1 [1 / 2 * (4 / 9)], steer 1 [1 / 2 * 1, 1 / 2 * 1]] := by
  -- one robot contributes `(1 + ∑ (1/x − 1))³`
  have hterm : ∀ l : List ℝ, 0 < 1 + (l.map fun x => x⁻¹ - 1).sum →
      (2 : ℝ) ^ (-3 * steer 1 l) = (1 + (l.map fun x => x⁻¹ - 1).sum) ^ 3 := by
    intro l hl
    have e : (l.map fun x : ℝ => x ^ (-1 / (1 : ℝ)) - 1) = l.map fun x => x⁻¹ - 1 :=
      List.map_congr_left fun x _ => by rw [div_one, Real.rpow_neg_one]
    rw [steer, e, show -3 * (-1 * Real.logb 2 (1 + (l.map fun x => x⁻¹ - 1).sum))
      = Real.logb 2 (1 + (l.map fun x => x⁻¹ - 1).sum) * (3 : ℕ) by push_cast; ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hl, Real.rpow_natCast]
  have hlt : ∀ k k' : List ℝ, 0 < (k'.map fun v => (2 : ℝ) ^ (-3 * v)).sum →
      (k'.map fun v => (2 : ℝ) ^ (-3 * v)).sum < (k.map fun v => (2 : ℝ) ^ (-3 * v)).sum →
      fleet 3 k < fleet 3 k' := fun k k' h₀ h =>
    mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two h₀ h) (by norm_num)
  constructor <;> refine hlt _ _ ?_ ?_ <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  · rw [hterm _ (by norm_num), hterm _ (by norm_num)]
    norm_num
  · rw [hterm _ (by norm_num), hterm _ (by norm_num), hterm _ (by norm_num),
      hterm _ (by norm_num)]
    norm_num
  · rw [hterm _ (by norm_num), hterm _ (by norm_num)]
    norm_num
  · rw [hterm _ (by norm_num), hterm _ (by norm_num), hterm _ (by norm_num),
      hterm _ (by norm_num)]
    norm_num

end Steerability

end SafeAgents

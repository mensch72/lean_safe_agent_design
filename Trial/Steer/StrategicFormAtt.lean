import Trial.Steer.StrategicForm

/-!
# Trial: the form of one robot's attainment steerability (plan task 4.5, part (A))

Proposition 1(a) of the steerability note, and the form of S⁺ in its Observation 1: a functional
`S` of the capabilities of a robot's goals that satisfies (sI1) to (sI4), (sI6) and (sI7) is
`log₂ ∑_g C_g^ζ′`, with `0 < ζ′ < 1` under (sI5′) and with `ζ′ > 1` under (sI5).  Here a profile of
capabilities is a list with entries in `[0, 1]`, not all 0 (`AttCaps`); at a profile of zeros the
form is `−∞`, and no real value is possible (`no_real_value_at_zero`).  The axioms are required for
all such lists.

* **The characterisation** (`attForm_iff`): the axioms (`AttAxioms`) hold iff `S` is a positive
  multiple of `steerAtt ζ′` with `ζ′ > 0`.  The factor is 1 iff two sure goals give one bit,
  `S [1, 1] = 1` (`attForm_bits`).  The proof is that of the aggregate over persons
  (`pRound_logSum`), read at `−log₂ C`: a product with a single goal shifts all values, and (sI4)
  with continuity says that a goal of small capability hardly counts.
* **(sI6) is redundant** (`AttAxioms.sI6`): it follows from (sI7) for a single goal, for profiles of
  any sizes.  So is the continuity of (sI2) (`attAxioms_iff_mono`, `StrategicFormAttCont.lean`).
* That (sI5′) gives `ζ′ < 1` and (sI5) gives `ζ′ > 1` is in `StrategicFormPref.lean`, with the two
  statements of the note (`prop1a`, `obs1_attForm`).

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {S : List ℝ → ℝ}

/-! ### The axioms -/

/-- the profiles of capabilities for which the attainment form is finite: all capabilities lie in
`[0, 1]`, and one is positive.

* `l`: the list of the capabilities

The result is that proposition. -/
def AttCaps (l : List ℝ) : Prop := (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) ∧ ∃ x ∈ l, 0 < x

/-- the capabilities for the conjunction goals of two independent models: the products of a
capability from each.

* `l`, `l'`: the capabilities in the two models

The result is the list of the products. -/
def conjCaps (l l' : List ℝ) : List ℝ := l.flatMap fun x => l'.map fun y => x * y

/-- **The axioms of Proposition 1(a)** for a functional on the lists of capabilities in `[0, 1]`
with a positive one, without (sI5), (sI5′) and (sI6).

* `S`: the steerability as a function of the list of capabilities, one for each goal

The result is the conjunction of the fields. -/
structure AttAxioms (S : List ℝ → ℝ) : Prop where
  /-- Neutrality: the order of the list does not matter. -/
  sI1 : ∀ l l' : List ℝ, AttCaps l → l.Perm l' → S l = S l'
  /-- Monotonicity, first part: strictly increasing in each capability. -/
  sI2_mono : ∀ (l₁ l₂ : List ℝ) (x y : ℝ), x < y → AttCaps (l₁ ++ x :: l₂) →
    AttCaps (l₁ ++ y :: l₂) → S (l₁ ++ x :: l₂) < S (l₁ ++ y :: l₂)
  /-- Monotonicity, second part: continuous, jointly in all capabilities. -/
  sI2_cont : ∀ l : List ℝ, AttCaps l → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ l' : List ℝ, AttCaps l' → NearList δ l l' → |S l' - S l| < ε
  /-- Independence: whether one profile is worse than another of the same size, if both have the
  same capability at one place, does not depend on that capability. -/
  sI3 : ∀ (l₁ l₂ m₁ m₂ : List ℝ) (z z' : ℝ), l₁.length = m₁.length → l₂.length = m₂.length →
    AttCaps (l₁ ++ z :: l₂) → AttCaps (m₁ ++ z :: m₂) → AttCaps (l₁ ++ z' :: l₂) →
    AttCaps (m₁ ++ z' :: m₂) →
      (S (l₁ ++ z :: l₂) < S (m₁ ++ z :: m₂) ↔ S (l₁ ++ z' :: l₂) < S (m₁ ++ z' :: m₂))
  /-- Unreachable Goal Invariance: a further goal of capability 0 does not change `S`. -/
  sI4 : ∀ l : List ℝ, AttCaps l → S (l ++ [0]) = S l
  /-- Composition Additivity: `S` is additive over independent product models with conjunction
  goals. -/
  sI7 : ∀ l l' : List ℝ, AttCaps l → AttCaps l' → S (conjCaps l l') = S l + S l'

/-- conjunctions with a single goal multiply all capabilities by its capability.

* `l`: the capabilities of the first model
* `γ`: the capability of the single goal

The result is `conjCaps l [γ] = l.map (· * γ)`. -/
theorem conjCaps_single (l : List ℝ) (γ : ℝ) : conjCaps l [γ] = l.map (· * γ) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : conjCaps (x :: l) [γ] = (x * γ) :: conjCaps l [γ] := rfl
    rw [this, ih, List.map_cons]

/-- **Why profiles of zeros are left out** (`AttCaps`): if the values are real numbers, strict
monotonicity and (sI7) for single goals contradict each other on all capabilities in `[0, 1]`,
because a conjunction with a goal of capability 0 has capability 0.  In the note `S` is `−∞` there.

* `S`: the steerability as a function of the list of capabilities
* `hm`: it is strictly increasing in the capability of a single goal
* `ha`: it is additive for the conjunction of two single goals

The result is a contradiction. -/
theorem no_real_value_at_zero (S : List ℝ → ℝ) (hm : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    x < y → S [x] < S [y]) (ha : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      S (conjCaps [x] [y]) = S [x] + S [y]) : False := by
  have key : ∀ y ∈ Icc (0 : ℝ) 1, S [y] = 0 := fun y hy => by
    have := ha 0 ⟨le_rfl, zero_le_one⟩ y hy
    rw [conjCaps_single, List.map_singleton, zero_mul] at this
    linarith
  have h := hm 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ one_pos
  rw [key 0 ⟨le_rfl, zero_le_one⟩, key 1 ⟨zero_le_one, le_rfl⟩] at h
  exact lt_irrefl _ h

/-- a single capability in `(0, 1]` is a profile.

* `x`: the capability (implicit)
* `h₀`, `h₁`: `0 < x ≤ 1`

The result is `AttCaps [x]`. -/
theorem attCaps_single {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ 1) : AttCaps [x] :=
  ⟨fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨h₀.le, h₁⟩, x, List.mem_singleton_self x, h₀⟩

/-- a further goal of capability 0 keeps a profile.

* `l`: the capabilities (implicit)
* `hl`: they are a profile

The result is `AttCaps (l ++ [0])`. -/
theorem AttCaps.append_zero {l : List ℝ} (hl : AttCaps l) : AttCaps (l ++ [0]) := by
  obtain ⟨h, x, hx, hx₀⟩ := hl
  refine ⟨fun y hy => ?_, x, List.mem_append_left _ hx, hx₀⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.1 hy]
    exact ⟨le_rfl, zero_le_one⟩

/-! ### The axioms imply the form -/

/-- **The positive capabilities decide**: by (sI1) and (sI4) a profile has the steerability of its
positive part.

* `S`: the steerability (implicit)
* `h`: the axioms
* `l`: a profile (implicit)
* `hl`: it is one

The result is that the positive part is a profile of capabilities in `(0, 1]`, that `S` agrees on it
with `S l`, and that the sums of powers with a positive exponent agree. -/
theorem AttAxioms.positive_part (h : AttAxioms S) {l : List ℝ} (hl : AttCaps l) :
    ∃ p : List ℝ, p ≠ [] ∧ (∀ x ∈ p, 0 < x ∧ x ≤ 1) ∧ S l = S p ∧
      ∀ ζ : ℝ, 0 < ζ → (l.map fun x => x ^ ζ).sum = (p.map fun x => x ^ ζ).sum := by
  classical
  set p := l.filter fun x => 0 < x with hp
  set z := l.filter fun x => !decide (0 < x) with hz
  have hperm : (p ++ z).Perm l := List.filter_append_perm _ l
  have hz₀ : z = List.replicate z.length 0 := List.eq_replicate_length.2 fun x hx => by
    obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
    exact le_antisymm (by simpa using hx') (hl.1 x hx).1
  obtain ⟨x, hx, hx₀⟩ := hl.2
  have hxp : x ∈ p := List.mem_filter.2 ⟨hx, by simpa using hx₀⟩
  have hp₁ : ∀ y ∈ p, 0 < y ∧ y ≤ 1 := fun y hy => by
    obtain ⟨hy, hy'⟩ := List.mem_filter.1 hy
    exact ⟨by simpa using hy', (hl.1 y hy).2⟩
  have hpa : AttCaps p := ⟨fun y hy => ⟨(hp₁ y hy).1.le, (hp₁ y hy).2⟩, x, hxp, hx₀⟩
  have hadd : ∀ n : ℕ, AttCaps (p ++ List.replicate n 0) ∧ S (p ++ List.replicate n 0) = S p := by
    intro n
    induction n with
    | zero => simpa using hpa
    | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc]
      exact ⟨ih.1.append_zero, (h.sI4 _ ih.1).trans ih.2⟩
  refine ⟨p, List.ne_nil_of_mem hxp, hp₁, ?_, fun ζ hζ => ?_⟩
  · rw [← h.sI1 _ _ (by rw [hz₀]; exact (hadd _).1) hperm, hz₀]
    exact (hadd _).2
  · rw [← (hperm.map fun x => x ^ ζ).sum_eq, List.map_append, List.sum_append, hz₀,
      List.map_replicate, Real.zero_rpow hζ.ne', List.sum_replicate, smul_zero, add_zero]

/-- **The axioms imply the form** (Proposition 1(a) and Observation 1 for one robot, necessity in
the sense of decision 15, without (sI5), (sI5′) and (sI6)): a functional on the profiles with the
axioms is a positive multiple of `log₂ ∑_g C_g^ζ′` for some `ζ′ > 0`.  Status [proved in Lean,
standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)
* `h`: the axioms

The result is the existence of the factor and the exponent. -/
theorem attForm_of_axioms (h : AttAxioms S) :
    ∃ κ ζ' : ℝ, 0 < κ ∧ 0 < ζ' ∧ ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l := by
  set f : ℝ → ℝ := fun x => (2 : ℝ) ^ (-x) with hf
  have hf₀ : ∀ x, 0 < f x := fun x => Real.rpow_pos_of_pos two_pos _
  have hf₁ : ∀ x, 0 ≤ x → f x ≤ 1 := fun x hx =>
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hx)
  have hfa : ∀ x y, x < y → f y < f x := fun x y hxy =>
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hxy)
  have hfm : ∀ x y, f (x + y) = f x * f y := fun x y => by
    simp only [hf]
    rw [neg_add, Real.rpow_add two_pos]
  have hatt : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 ≤ x) → AttCaps (l.map f) := by
    intro l hne hl
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨(hf₀ x).le, hf₁ x (hl x hx)⟩
    · obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨f x, by simp, hf₀ x⟩
  set Ψ : Multiset ℝ → ℝ := fun m => -S (m.map f).toList with hΨdef
  have hΨ : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 ≤ x) → Ψ (l : Multiset ℝ) = -S (l.map f) := by
    intro l hne hl
    have hp : (l.map f).Perm (Multiset.map f (l : Multiset ℝ)).toList := by
      rw [Multiset.map_coe]
      exact (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)).symm
    exact congrArg Neg.neg (h.sI1 _ _ (hatt l hne hl) hp).symm
  -- a common factor adds the steerability of the single goal
  have hshift : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 ≤ x) → ∀ d : ℝ, 0 ≤ d →
      Ψ ((l : Multiset ℝ).map (· + d)) = Ψ (l : Multiset ℝ) + -S [f d] := by
    intro l hne hl d hd
    rw [Multiset.map_coe, hΨ _ (by simpa using hne) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact add_nonneg (hl y hy) hd), hΨ l hne hl]
    have e : (l.map (· + d)).map f = conjCaps (l.map f) [f d] := by
      rw [conjCaps_single, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => hfm x d
    rw [e, h.sI7 _ _ (hatt l hne hl) (attCaps_single (hf₀ d) (hf₁ d hd))]
    ring
  obtain ⟨hκ, hone⟩ := halfline_additive_linear (fun x => -S [f x])
    (fun x hx y hy hxy => neg_lt_neg (h.sI2_mono [] [] _ _ (hfa x y hxy)
      (attCaps_single (hf₀ y) (hf₁ y hy)) (attCaps_single (hf₀ x) (hf₁ x hx))))
    (fun x y hx hy => by
      have := h.sI7 [f x] [f y] (attCaps_single (hf₀ x) (hf₁ x hx))
        (attCaps_single (hf₀ y) (hf₁ y hy))
      rw [conjCaps_single, List.map_singleton, ← hfm] at this
      rw [this]
      ring)
  have key := pRound_logSum (Φ := Ψ) quasiArithRepSeq_holds
    (fun r x y hr hx hxy => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep r
      change ∀ z ∈ l, 0 ≤ z at hr
      change Ψ (x ::ₘ (l : Multiset ℝ)) < Ψ (y ::ₘ (l : Multiset ℝ))
      have hx' := List.forall_mem_cons.2 ⟨hx, hr⟩
      have hy' := List.forall_mem_cons.2 ⟨hx.trans hxy.le, hr⟩
      rw [Multiset.cons_coe, Multiset.cons_coe, hΨ _ (List.cons_ne_nil _ _) hx',
        hΨ _ (List.cons_ne_nil _ _) hy']
      exact neg_lt_neg (h.sI2_mono [] (l.map f) _ _ (hfa x y hxy)
        (hatt _ (List.cons_ne_nil _ _) hy') (hatt _ (List.cons_ne_nil _ _) hx')))
    (fun m hne hm ε hε => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      change ∀ z ∈ l, 0 ≤ z at hm
      have hne : l ≠ [] := fun e => hne (by rw [e]; rfl)
      obtain ⟨η, hη, H⟩ := h.sI2_cont _ (hatt l hne hm) ε hε
      obtain ⟨δ, hδ, H'⟩ := exists_nearList_map (D := Ici 0) (f := f)
        ((Real.continuous_const_rpow two_ne_zero).comp continuous_neg).continuousOn l hm hη
      refine ⟨δ, hδ, ?_⟩
      rintro m' _ hm' ⟨xs, ys, hxs, rfl, hn⟩
      have hp : l.Perm xs := Multiset.coe_eq_coe.1 hxs.symm
      obtain ⟨zs, hz, hzp⟩ := List.perm_comp_forall₂ hp hn
      have hzs : ∀ x ∈ zs, 0 ≤ x := fun x hx => hm' x (hzp.mem_iff.1 hx)
      have hzne : zs ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by
        rw [hz.length_eq, e]; rfl))
      have e : Ψ (ys : Multiset ℝ) = Ψ (zs : Multiset ℝ) :=
        congrArg Ψ (Multiset.coe_eq_coe.2 hzp.symm)
      have := H _ (hatt zs hzne hzs) (H' zs hzs hz)
      change |Ψ (ys : Multiset ℝ) - Ψ (l : Multiset ℝ)| < ε
      rwa [e, hΨ _ hzne hzs, hΨ _ hne hm, show -S (zs.map f) - -S (l.map f)
        = -(S (zs.map f) - S (l.map f)) by ring, abs_neg])
    (fun r₁ r₂ z z' hc hr₁ hr₂ hz hz' => by
      obtain ⟨l₁, rfl⟩ := Quot.exists_rep r₁
      obtain ⟨l₂, rfl⟩ := Quot.exists_rep r₂
      change ∀ z ∈ l₁, 0 ≤ z at hr₁
      change ∀ z ∈ l₂, 0 ≤ z at hr₂
      change Ψ (z ::ₘ (l₁ : Multiset ℝ)) < Ψ (z ::ₘ (l₂ : Multiset ℝ))
        ↔ Ψ (z' ::ₘ (l₁ : Multiset ℝ)) < Ψ (z' ::ₘ (l₂ : Multiset ℝ))
      have a := fun (w : ℝ) (hw : 0 ≤ w) => List.forall_mem_cons.2 ⟨hw, hr₁⟩
      have b := fun (w : ℝ) (hw : 0 ≤ w) => List.forall_mem_cons.2 ⟨hw, hr₂⟩
      simp only [Multiset.cons_coe]
      rw [hΨ _ (List.cons_ne_nil _ _) (a z hz), hΨ _ (List.cons_ne_nil _ _) (b z hz),
        hΨ _ (List.cons_ne_nil _ _) (a z' hz'), hΨ _ (List.cons_ne_nil _ _) (b z' hz'),
        neg_lt_neg_iff, neg_lt_neg_iff]
      exact h.sI3 [] _ [] _ (f z) (f z') rfl
        (by simpa using (show l₁.length = l₂.length from hc).symm)
        (hatt _ (List.cons_ne_nil _ _) (b z hz)) (hatt _ (List.cons_ne_nil _ _) (a z hz))
        (hatt _ (List.cons_ne_nil _ _) (b z' hz')) (hatt _ (List.cons_ne_nil _ _) (a z' hz')))
    one_pos
    (fun m m' k hne hm hm' hc hk => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      obtain ⟨l', rfl⟩ := Quot.exists_rep m'
      change ∀ z ∈ l, 0 ≤ z at hm
      change ∀ z ∈ l', 0 ≤ z at hm'
      have hne : l ≠ [] := fun e => hne (by rw [e]; rfl)
      have hne' : l' ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by
        rw [show l.length = l'.length from hc, e]; rfl))
      have hd : 0 ≤ 1 * Real.logb 2 (k : ℝ) := by
        rw [one_mul]
        exact Real.logb_nonneg one_lt_two (by exact_mod_cast hk)
      change Ψ ((l : Multiset ℝ).map (· + 1 * Real.logb 2 k)) - Ψ (l : Multiset ℝ)
        = Ψ ((l' : Multiset ℝ).map (· + 1 * Real.logb 2 k)) - Ψ (l' : Multiset ℝ)
      rw [hshift l hne hm _ hd, hshift l' hne' hm' _ hd]
      ring)
    (fun m hne hm ε hε => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      change ∀ z ∈ l, 0 ≤ z at hm
      have hne : l ≠ [] := fun e => hne (by rw [e]; rfl)
      have hla := hatt l hne hm
      obtain ⟨δ, hδ, H⟩ := h.sI2_cont _ hla.append_zero ε hε
      refine ⟨max 0 (-Real.logb 2 δ), fun k _ hB => ?_⟩
      set t := 1 * Real.logb 2 (k : ℝ) with ht
      have ht₀ : 0 ≤ t := (le_max_left _ _).trans hB.le
      have htδ : f t < δ := by
        have := hfa _ _ ((le_max_right _ _).trans_lt hB)
        simpa only [hf, neg_neg, Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hδ] using this
      change |Ψ (t ::ₘ (l : Multiset ℝ)) - Ψ (l : Multiset ℝ)| < ε
      have hp : ((t :: l).map f).Perm (l.map f ++ [f t]) :=
        (List.perm_append_singleton (f t) (l.map f)).symm
      have htl := hatt (t :: l) (List.cons_ne_nil _ _) (List.forall_mem_cons.2 ⟨ht₀, hm⟩)
      have hla' : AttCaps (l.map f ++ [f t]) :=
        ⟨fun y hy => htl.1 y (hp.mem_iff.2 hy), f t, by simp, hf₀ t⟩
      have hn : NearList δ (l.map f ++ [0]) (l.map f ++ [f t]) := by
        unfold NearList
        refine List.rel_append (List.forall₂_same.2 fun x _ => by
          rw [sub_self, abs_zero]; exact hδ) (List.Forall₂.cons ?_ List.Forall₂.nil)
        rwa [zero_sub, abs_neg, abs_of_pos (hf₀ t)]
      have := H _ hla' hn
      rw [Multiset.cons_coe, hΨ _ (List.cons_ne_nil _ _) (List.forall_mem_cons.2 ⟨ht₀, hm⟩),
        hΨ l hne hm, h.sI1 _ _ htl hp, ← h.sI4 _ hla,
        show -S (l.map f ++ [f t]) - -S (l.map f ++ [0])
          = -(S (l.map f ++ [f t]) - S (l.map f ++ [0])) by ring, abs_neg]
      exact this)
    hκ
    (fun x hx => by
      have : Ψ {x} = -S [f x] := hΨ [x] (List.cons_ne_nil _ _) fun y hy => by
        rw [List.mem_singleton.1 hy]; exact hx
      rw [this]
      exact hone x hx)
  obtain ⟨κ, ζ, hκ, hζ, hform⟩ := key
  refine ⟨κ, ζ, hκ, hζ, fun l hl => ?_⟩
  obtain ⟨p, hp, hp₁, e, es⟩ := h.positive_part hl
  set v := p.map fun x => -Real.logb 2 x with hv
  have hv₀ : ∀ x ∈ v, 0 ≤ x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact neg_nonneg.2 (Real.logb_nonpos one_lt_two (hp₁ y hy).1.le (hp₁ y hy).2)
  have hvf : v.map f = p := by
    rw [hv, List.map_map]
    conv_rhs => rw [← List.map_id p]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp, hf, neg_neg, id]
    exact Real.rpow_logb two_pos (by norm_num) (hp₁ x hx).1
  have hvne : v ≠ [] := by simpa [hv] using hp
  have := hform (v : Multiset ℝ) (fun e => hvne ((Multiset.coe_eq_zero _).1 e)) hv₀
  rw [hΨ v hvne hv₀, hvf, Multiset.map_coe, Multiset.sum_coe] at this
  have es' : (v.map fun x => (2 : ℝ) ^ (-(ζ * x))) = p.map fun x => x ^ ζ := by
    rw [hv, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp]
    rw [show -(ζ * -Real.logb 2 x) = Real.logb 2 x * ζ by ring, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) (hp₁ x hx).1]
  rw [es'] at this
  rw [e, steerAtt, es ζ hζ]
  linarith

/-! ### The form satisfies the axioms -/

/-- the sum of the powers of a profile is positive.

* `l`: the capabilities (implicit)
* `hl`: they are a profile
* `ζ`: the exponent

The result is `0 < ∑ x^ζ`. -/
theorem AttCaps.sum_pos {l : List ℝ} (hl : AttCaps l) (ζ : ℝ) :
    0 < (l.map fun x => x ^ ζ).sum := by
  obtain ⟨h, x, hx, hx₀⟩ := hl
  refine (Real.rpow_pos_of_pos hx₀ ζ).trans_le
    (List.single_le_sum (fun y hy => ?_) _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact Real.rpow_nonneg (h z hz).1 ζ

/-- sums of powers multiply over conjunction goals, and conjunctions of profiles are profiles.

* `ζ`: the exponent
* `l`, `l'`: the capabilities in the two models (implicit)
* `hl`, `hl'`: they are profiles

The result is the conjunction of the two statements. -/
theorem AttCaps.conj (ζ : ℝ) {l l' : List ℝ} (hl : AttCaps l) (hl' : AttCaps l') :
    AttCaps (conjCaps l l') ∧ ((conjCaps l l').map fun x => x ^ ζ).sum
      = (l.map fun x => x ^ ζ).sum * (l'.map fun x => x ^ ζ).sum := by
  refine ⟨⟨fun z hz => ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact ⟨mul_nonneg (hl.1 x hx).1 (hl'.1 y hy).1,
      (mul_le_of_le_one_left (hl'.1 y hy).1 (hl.1 x hx).2).trans (hl'.1 y hy).2⟩
  · obtain ⟨-, x, hx, hx₀⟩ := hl
    obtain ⟨-, y, hy, hy₀⟩ := hl'
    exact ⟨x * y, List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩, mul_pos hx₀ hy₀⟩
  · have hl₀ := hl.1
    clear hl
    induction l with
    | nil => simp [conjCaps]
    | cons x l ih =>
      have e : conjCaps (x :: l) l' = (l'.map fun y => x * y) ++ conjCaps l l' := rfl
      have e₁ : (l'.map fun y => x * y).map (fun x => x ^ ζ) = l'.map fun y => x ^ ζ * y ^ ζ := by
        rw [List.map_map]
        exact List.map_congr_left fun y hy =>
          Real.mul_rpow (hl₀ x List.mem_cons_self).1 (hl'.1 y hy).1
      rw [e, List.map_append, List.sum_append, ih fun y hy => hl₀ y (List.mem_cons_of_mem _ hy),
        e₁, List.sum_map_mul_left, List.map_cons, List.sum_cons]
      ring

/-- a functional of the form orders the profiles by the sums of powers.

* `S`: the steerability (implicit)
* `κ`, `ζ'`: the factor and the exponent (implicit)
* `hκ`: `0 < κ`
* `h`: `S` has the form
* `l`, `l'`: two lists (implicit)
* `hl`, `hl'`: they are profiles

The result is `S l < S l' ↔ ∑ x^ζ' (over l) < ∑ x^ζ' (over l')`. -/
theorem attForm_lt_iff {κ ζ' : ℝ} (hκ : 0 < κ)
    (h : ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l) {l l' : List ℝ} (hl : AttCaps l)
    (hl' : AttCaps l') :
    S l < S l' ↔ (l.map fun x => x ^ ζ').sum < (l'.map fun x => x ^ ζ').sum := by
  rw [h l hl, h l' hl', mul_lt_mul_iff_right₀ hκ, steerAtt, steerAtt,
    Real.logb_lt_logb_iff one_lt_two (hl.sum_pos ζ') (hl'.sum_pos ζ')]

/-- **The form satisfies the axioms** (sufficiency in the sense of decision 15).

* `S`: the steerability (implicit)
* `κ`, `ζ'`: the factor and the exponent (implicit)
* `hκ`, `hζ`: they are positive
* `h`: `S` has the form

The result is `AttAxioms S`. -/
theorem attAxioms_of_form {κ ζ' : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ')
    (h : ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l) : AttAxioms S := by
  have hc : SPContinuous (Icc 0 1) fun l => (l.map fun x => x ^ ζ').sum :=
    SepForm.continuous (G := fun _ t => t) (φ := fun _ x => x ^ ζ') (S := univ)
      (fun l _ _ => by rw [mapIdx_const]) (fun _ _ _ => mem_univ _)
      (fun _ => continuousOn_id.rpow_const fun _ _ => Or.inr hζ.le) fun _ _ => continuousOn_id
  refine ⟨fun l l' hl hp => ?_, fun l₁ l₂ x y hxy hx hy => ?_, fun l hl ε hε => ?_,
    fun l₁ l₂ m₁ m₂ z z' _ _ a b c d => ?_, fun l hl => ?_, fun l l' hl hl' => ?_⟩
  · obtain ⟨x, hx, hx₀⟩ := hl.2
    rw [h l hl, h l' ⟨fun x hx => hl.1 x (hp.mem_iff.2 hx), x, hp.mem_iff.1 hx, hx₀⟩, steerAtt,
      steerAtt, (hp.map _).sum_eq]
  · rw [attForm_lt_iff hκ h hx hy]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    linarith [Real.rpow_lt_rpow (hx.1 x (by simp)).1 hxy hζ]
  · obtain ⟨η, hη, H⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_logb (b := 2) (hl.sum_pos ζ').ne') (ε / κ) (div_pos hε hκ)
    obtain ⟨δ, hδ, H'⟩ := hc l hl.1 η hη
    refine ⟨δ, hδ, fun l' hl' hn => ?_⟩
    have h₁ := H (by rw [Real.dist_eq]; exact H' l' hl'.1 hn)
    rw [Real.dist_eq, lt_div_iff₀ hκ] at h₁
    rw [h l hl, h l' hl', ← mul_sub, abs_mul, abs_of_pos hκ, mul_comm]
    exact h₁
  · rw [attForm_lt_iff hκ h a b, attForm_lt_iff hκ h c d]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    constructor <;> intro h <;> linarith
  · rw [h _ hl.append_zero, h l hl, steerAtt, steerAtt, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Real.zero_rpow hζ.ne', add_zero]
  · obtain ⟨ha, hs⟩ := hl.conj ζ' hl'
    rw [h _ ha, h l hl, h l' hl', steerAtt, steerAtt, steerAtt, hs,
      Real.logb_mul (hl.sum_pos ζ').ne' (hl'.sum_pos ζ').ne', mul_add]

/-- **The form of the attainment steerability** (Proposition 1(a) and Observation 1 for one robot,
without (sI5) and (sI5′), both directions).  Status [proved in Lean, standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is: `S` is a positive multiple of `steerAtt ζ'` with `ζ' > 0` on the profiles iff it
satisfies the axioms. -/
theorem attForm_iff :
    (∃ κ ζ' : ℝ, 0 < κ ∧ 0 < ζ' ∧ ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l) ↔
      AttAxioms S :=
  ⟨fun ⟨_, _, hκ, hζ, h⟩ => attAxioms_of_form hκ hζ h, attForm_of_axioms⟩

/-- **(sI6) follows from (sI7)** for a single goal, for two profiles of any sizes.

* `S`: the steerability (implicit)
* `h`: the axioms
* `γ`: the discount factor (implicit)
* `hγ`, `hγ₁`: `0 < γ < 1`
* `l`, `l'`: two lists (implicit)
* `hl`, `hl'`: they are profiles
* `hlt`: `S l < S l'`

The result is that the order is kept by the common factor. -/
theorem AttAxioms.sI6 (h : AttAxioms S) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {l l' : List ℝ}
    (hl : AttCaps l) (hl' : AttCaps l') (hlt : S l < S l') :
    S (l.map (· * γ)) < S (l'.map (· * γ)) := by
  rw [← conjCaps_single, ← conjCaps_single, h.sI7 _ _ hl (attCaps_single hγ hγ₁.le),
    h.sI7 _ _ hl' (attCaps_single hγ hγ₁.le)]
  exact add_lt_add_left hlt _

/-- **The attainment form in bits**: the factor is 1 iff two sure goals give one bit.

* `S`: the steerability (implicit)

The result is: `S` is `steerAtt ζ'` with `ζ' > 0` on the profiles iff it satisfies the axioms and
`S [1, 1] = 1`. -/
theorem attForm_bits :
    (∃ ζ' : ℝ, 0 < ζ' ∧ ∀ l : List ℝ, AttCaps l → S l = steerAtt ζ' l) ↔
      AttAxioms S ∧ S [1, 1] = 1 := by
  have hv : AttCaps [1, 1] := ⟨fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
    rw [hy]
    exact ⟨zero_le_one, le_rfl⟩, 1, by simp, one_pos⟩
  have e : ∀ ζ : ℝ, steerAtt ζ [1, 1] = 1 := fun ζ => by
    simp only [steerAtt, List.map_cons, List.map_nil, Real.one_rpow, List.sum_cons, List.sum_nil,
      add_zero, one_add_one_eq_two]
    exact Real.logb_self_eq_one one_lt_two
  constructor
  · rintro ⟨ζ', hζ, h⟩
    exact ⟨attAxioms_of_form one_pos hζ fun l hl => by rw [one_mul]; exact h l hl, by
      rw [h _ hv, e]⟩
  · rintro ⟨h, hu⟩
    obtain ⟨κ, ζ', -, hζ, hf⟩ := attForm_of_axioms h
    rw [hf _ hv, e, mul_one] at hu
    exact ⟨ζ', hζ, fun l hl => by rw [hf l hl, hu, one_mul]⟩

end Steerability

end SafeAgents

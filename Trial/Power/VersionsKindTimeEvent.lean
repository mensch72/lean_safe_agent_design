import Trial.Power.VersionsKindTimeRate

/-!
# A count that reads kinds and durations: a factor per event and a rate per unit of time

In `Trial/Power/VersionsKindTimeRate.lean` a wait may be split into two events, and then each kind
of events keeps a rate per unit of time and no factor per event. Here the split is given up. Instead
the count may read less of a goal: the kinds of the events before it in their order, the time spent
in events of each kind, and its probability, but not how the time is spread over events of the same
kind, nor how long the event takes that begins at the goal (`arrivalByKind`).

* **The characterisation** (`kindEvent_iff`): exactly the counts
  `V(s) = 1 + (f_k a_k^d)^ζ Σ q^ζ V(c)` are left, `k` the kind and `d` the duration of the event at
  `s`. So each kind keeps a factor `f_k > 0` per event and a rate `a_k > 0` per unit of time, and
  the exponent `ζ > 0` is the same for all kinds. The numbers are determined (`kindEvent_unique`).
* **Only the time of arrival** (`kindArrival_iff`): if the count reads only the whole time until the
  goal, all kinds have the same rate, and each keeps a factor per event of its own.

The split of a wait and reading only the way to a goal exclude each other
(`Trial/Power/VersionsKindTimeVerdicts.lean`).
-/

namespace SafeAgents

open Set

variable {κ : Type}

/-! ### The counts -/

/-- **The count with a factor per event and a rate per unit of time for each kind**: at a state
whose event is of the kind `k` and takes the time `d`, `V(s) = 1 + (f_k a_k^d)^ζ Σ q^ζ V(c)`. Every
goal counts 1, however long the event takes that begins there.

* `κ`: the kinds (implicit)
* `f`: the factor per event of each kind
* `a`: the rate per unit of time of each kind
* `ζ`: the exponent

The result is a count that reads kinds and durations. -/
noncomputable def kindEventCount (f a : κ → ℝ) (ζ : ℝ) : KindTimeCountObject κ :=
  kindShapeCount (fun _ _ => 1) (fun k d => (f k * a k ^ d) ^ ζ) fun _ => ζ

/-- the discount of an event with a factor and a rate is positive, and it never rises or never falls
with the duration.

* `f`, `a`, `ζ`: the factor, the rate and the exponent (implicit)
* `hf`: `0 < f`
* `ha`: `0 < a`
* `hζ`: `0 ≤ ζ`

The result is the conjunction of the two statements. -/
theorem eventDiscount_mono {f a ζ : ℝ} (hf : 0 < f) (ha : 0 < a) (hζ : 0 ≤ ζ) :
    (∀ d : ℝ, 0 ≤ d → 0 < (f * a ^ d) ^ ζ) ∧
      (MonotoneOn (fun d : ℝ => (f * a ^ d) ^ ζ) (Ici 0) ∨
        AntitoneOn (fun d : ℝ => (f * a ^ d) ^ ζ) (Ici 0)) := by
  have hpos : ∀ d : ℝ, 0 < f * a ^ d := fun d => mul_pos hf (Real.rpow_pos_of_pos ha d)
  refine ⟨fun d _ => Real.rpow_pos_of_pos (hpos d) ζ, ?_⟩
  rcases le_total 1 a with h | h
  · exact Or.inl fun d _ d' _ hd => Real.rpow_le_rpow (hpos d).le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hd) hf.le) hζ
  · exact Or.inr fun d _ d' _ hd => Real.rpow_le_rpow (hpos d').le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha h hd) hf.le) hζ

/-- with events of one kind the count has the shape of this kind.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates
* `ζ`: the exponent
* `k`: the kind

The result is this shape on the domain. -/
theorem kindEventCount_shape (f a : κ → ℝ) (ζ : ℝ) (k : κ) :
    G3ShapeWith ((kindEventCount f a ζ).pure k) durDagDomainT (fun _ => 1)
      (fun d => (f k * a k ^ d) ^ ζ) ζ :=
  kindShapeCount_shape _ _ (fun _ => ζ) k

/-- **The counts with a factor and a rate for each kind meet the shared axioms**.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates (implicit)
* `ζ`: the exponent (implicit)
* `hf`, `ha`, `hζ`: they are positive

The result is `KindTimeBase (kindEventCount f a ζ)`. -/
theorem kindEventCount_base {f a : κ → ℝ} {ζ : ℝ} (hf : ∀ k, 0 < f k) (ha : ∀ k, 0 < a k)
    (hζ : 0 < ζ) : KindTimeBase (kindEventCount f a ζ) where
  unit k := durShapeCount_compat (c := fun _ => 1) (δ := fun d => (f k * a k ^ d) ^ ζ)
    (mul_pos (hf k) (ha k)) hζ rfl (by simp only [Real.rpow_one])
  shape k := ⟨_, _, _, (eventDiscount_mono (hf k) (ha k) hζ.le).1,
    (eventDiscount_mono (hf k) (ha k) hζ.le).2, monotoneOn_const, kindEventCount_shape f a ζ k⟩
  oneEvent := kindShapeCount_axiomRec _ _ _

/-- what a way counts before the exponent is applied: the product of the factors of its events and
of the powers of the rates by the time spent in each kind.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates
* `l`: the kinds of the events on the way
* `t`: the time spent in events of each kind

The result is a real number. -/
noncomputable def wayWeight (f a : κ → ℝ) (l : List κ) (t : κ →₀ ℝ) : ℝ :=
  (l.map f).prod * t.prod fun k x => a k ^ x

/-- what a way counts is positive.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates (implicit)
* `hf`, `ha`: they are positive
* `l`: the kinds of the events on the way
* `t`: the time spent in events of each kind

The result is `0 < wayWeight f a l t`. -/
theorem wayWeight_pos {f a : κ → ℝ} (hf : ∀ k, 0 < f k) (ha : ∀ k, 0 < a k) (l : List κ)
    (t : κ →₀ ℝ) : 0 < wayWeight f a l t := by
  refine mul_pos (List.prod_pos fun x hx => ?_)
    (Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (ha k) _)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact hf k

/-- one more event at the front of a way multiplies what it counts.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates (implicit)
* `ha`: the rates are positive
* `k`: the kind of the event
* `x`: its duration
* `l`: the kinds of the other events
* `t`: the time spent in them, by kind

The result is that equality. -/
theorem wayWeight_cons {f a : κ → ℝ} (ha : ∀ k, 0 < a k) (k : κ) (x : ℝ) (l : List κ)
    (t : κ →₀ ℝ) :
    wayWeight f a (k :: l) (Finsupp.single k x + t) = f k * a k ^ x * wayWeight f a l t := by
  unfold wayWeight
  rw [List.map_cons, List.prod_cons, Finsupp.prod_add_index' (fun k => Real.rpow_zero _)
    (fun k x y => Real.rpow_add (ha k) x y),
    Finsupp.prod_single_index (h := fun k x => a k ^ x) (Real.rpow_zero _)]
  ring

/-- the product of the discounts of the events on a way follows from their kinds and the time spent
in each kind.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates (implicit)
* `ζ`: the exponent
* `hf`, `ha`: the factors and the rates are positive
* `l`: the kinds and durations of the events on the way

The result is that equality. -/
theorem prod_eventDiscount {f a : κ → ℝ} (ζ : ℝ) (hf : ∀ k, 0 < f k) (ha : ∀ k, 0 < a k)
    (l : List (κ × ℝ)) :
    (l.map fun e => (f e.1 * a e.1 ^ e.2) ^ ζ).prod =
      wayWeight f a (l.map Prod.fst) (l.map fun e => Finsupp.single e.1 e.2).sum ^ ζ := by
  induction l with
  | nil => simp [wayWeight]
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.map_cons, List.sum_cons,
      wayWeight_cons ha, Real.mul_rpow (mul_pos (hf _) (Real.rpow_pos_of_pos (ha _) _)).le
        (wayWeight_pos hf ha _ _).le]

/-- **The counts with a factor and a rate for each kind read of a goal** only the way to it, by
kind.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates (implicit)
* `ζ`: the exponent
* `hf`, `ha`: the factors and the rates are positive

The result is `ReadsOnly arrivalByKind (kindEventCount f a ζ)`. -/
theorem kindEventCount_readsOnly {f a : κ → ℝ} (ζ : ℝ) (hf : ∀ k, 0 < f k) (ha : ∀ k, 0 < a k) :
    ReadsOnly arrivalByKind (kindEventCount f a ζ) :=
  kindShapeCount_readsOnly ζ (fun b => wayWeight f a b.1 b.2.1 ^ ζ * b.2.2 ^ ζ) fun g => by
    unfold goalWeight arrivalByKind
    rw [prod_eventDiscount ζ hf ha, mul_one]

/-! ### The axioms leave no other count -/

/-- a positive function of the duration for which only the sum of two durations matters in a product
is a factor times a power, and both can be written with the exponent `ζ`.

* `δ`: the function (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `hpos`: `0 < δ d` for `d ≥ 0`
* `hmono`: `δ` never falls or never rises on `[0, ∞)`
* `hadd`: `δ (x + y) * δ 0 = δ x * δ y` for `x, y ≥ 0`

The result is `δ d = (f * a ^ d) ^ ζ` for `d ≥ 0`, for some positive `f`, `a`. -/
theorem discount_form {δ : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ) (hpos : ∀ d, 0 ≤ d → 0 < δ d)
    (hmono : MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0))
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → δ (x + y) * δ 0 = δ x * δ y) :
    ∃ f a : ℝ, 0 < f ∧ 0 < a ∧ ∀ d, 0 ≤ d → δ d = (f * a ^ d) ^ ζ := by
  have h0 : 0 < δ 0 := hpos 0 le_rfl
  have hr : 0 < δ 1 / δ 0 := div_pos (hpos 1 zero_le_one) h0
  have hg := lemmaD_mul (δ := fun d => δ d / δ 0) (fun d hd => div_pos (hpos d hd) h0)
    (hmono.imp (fun h x hx y hy hxy => div_le_div_of_nonneg_right (h hx hy hxy) h0.le)
      fun h x hx y hy hxy => div_le_div_of_nonneg_right (h hx hy hxy) h0.le)
    (fun x hx y hy => by
      have := hadd x y hx hy
      field_simp
      linear_combination this)
  refine ⟨δ 0 ^ (1 / ζ), (δ 1 / δ 0) ^ (1 / ζ), Real.rpow_pos_of_pos h0 _,
    Real.rpow_pos_of_pos hr _, fun d hd => ?_⟩
  have h1 : (δ 0 ^ (1 / ζ)) ^ ζ = δ 0 := by
    rw [← Real.rpow_mul h0.le, one_div_mul_cancel hζ.ne', Real.rpow_one]
  have h2 : (((δ 1 / δ 0) ^ (1 / ζ)) ^ d) ^ ζ = (δ 1 / δ 0) ^ d := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 1
    field_simp
  rw [Real.mul_rpow (Real.rpow_nonneg h0.le _)
    (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _), h1, h2]
  have h3 : δ d / δ 0 = (δ 1 / δ 0) ^ d := hg d hd
  rw [← h3]
  field_simp

/-- **Each kind alone**: a count that meets the shared axioms and reads of a goal only the way to
it, by kind, has with events of one kind an own count of 1 and a discount with a factor per event
and a rate per unit of time.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hB`: the shared axioms
* `hG`: of a goal the count reads only the way to it, by kind
* `k`: the kind

The result is this shape, for some positive factor, rate and exponent. -/
theorem kindEvent_pure {V : KindTimeCountObject κ} (hB : KindTimeBase V)
    (hG : ReadsOnly arrivalByKind V) (k : κ) :
    ∃ f a ζ : ℝ, 0 < f ∧ 0 < a ∧ 0 < ζ ∧
      G3ShapeWith (V.pure k) durDagDomainT (fun _ => 1) (fun d => (f * a ^ d) ^ ζ) ζ := by
  obtain ⟨V₁, ⟨h0, h1, h2, h3, h4, h5, h6⟩, hV₁⟩ := hB.unit k
  obtain ⟨a₀, ζ, ha₀, hζ, hN⟩ := firstTheoremCountGraphN2 V₁ h0 h1 h2 h3 h4 h5 h6
  have hU : AxiomG3UnitSM (V.pure k) a₀ ζ := fun M πr h s hA =>
    (hV₁ M πr h s hA).trans (hN M πr h s hA)
  obtain ⟨c, δ, ζ', hpos, hmono, -, hSh⟩ := hB.shape k
  obtain ⟨hc1, -⟩ := shape_unit_values hU hSh
  obtain rfl : ζ' = ζ := shape_exponent ha₀ hU hSh
  have hV : ShapeOnBranch V (fun _ => c) (fun _ => δ) (fun _ => ζ') k k k := by
    intro p r hp hr x y x' y' hx hy hx' hy'
    obtain ⟨hD, hπ⟩ := branch_adm hp hr hx hy hx' hy'
    rw [branchLab_same]
    exact eq_durShapeCount_of_shape hSh (fun _ _ => rfl) (fun _ _ => rfl) hD hπ 0 0
  have hδ1 : ∀ _ : κ, δ 1 ≠ 0 := fun _ => (hpos 1 zero_le_one).ne'
  have hc : ∀ x, 0 ≤ x → c x = 1 := fun x hx =>
    branch_own hG (fun _ => hc1) hδ1 (fun _ => hζ) hV hx
  have hadd : ∀ x y, 0 ≤ x → 0 ≤ y → δ (x + y) * δ 0 = δ x * δ y := fun x y hx hy =>
    branch_discount hG (fun _ => hc1) hδ1 (fun _ => hζ) hV (add_nonneg hx hy) le_rfl hx hy
      fun p => by simp [arrivalByKind, ← Finsupp.single_add]
  obtain ⟨f, a, hf, ha, hδ⟩ := discount_form hζ hpos hmono hadd
  refine ⟨f, a, ζ', hf, ha, hζ, fun w m v r => ?_⟩
  have hw : 0 ≤ w := by
    obtain ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, -, hw, -, -⟩ := r
    exact hw ▸ hD.2.1 s
  rw [hSh w m v r, durRule, durRule, hc w hw, hδ w hw]

/-- a count that meets the shared axioms and has, with events of the kind `k` only, an own count of
1 and a discount with a factor and a rate, is the count with these numbers for each kind.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hB`: the shared axioms
* `f`, `a`, `ζ`: the factors, the rates and the exponents (implicit)
* `hf`, `ha`, `hζ`: they are positive
* `hS`: the shape of `V` with events of each kind

The result is that the two counts agree on the domain. -/
theorem sameCount_event {V : KindTimeCountObject κ} (hB : KindTimeBase V) {f a ζ : κ → ℝ}
    (hf : ∀ k, 0 < f k) (ha : ∀ k, 0 < a k) (hζ : ∀ k, 0 < ζ k)
    (hS : ∀ k, G3ShapeWith (V.pure k) durDagDomainT (fun _ => 1)
      (fun d => (f k * a k ^ d) ^ ζ k) (ζ k)) :
    SameCount V (kindShapeCount (fun _ _ => 1) (fun k d => (f k * a k ^ d) ^ ζ k) ζ) := by
  intro n St Ar Ah Γ M d lab πr h s hD hπ
  exact kindShape_of_rec (V := V) (c := fun _ _ => 1) (δ := fun k d => (f k * a k ^ d) ^ ζ k)
    (ζ := ζ) (b := 1) zero_le_one (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => rfl)
    (fun k => (eventDiscount_mono (hf k) (ha k) (hζ k).le).1) hζ hS hB.oneEvent hD hπ lab h s

/-- **What the axioms leave** (one direction of `kindEvent_iff`): a count that meets the shared
axioms and reads of a goal only the way to it, by kind, has a factor per event and a rate per unit
of time for each kind and one exponent.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hB`: the shared axioms
* `hG`: of a goal the count reads only the way to it, by kind

The result is that `V` agrees with `kindEventCount f a ζ` on the domain, for some positive `f`, `a`,
`ζ`. -/
theorem kindEvent_form {V : KindTimeCountObject κ} (hB : KindTimeBase V)
    (hG : ReadsOnly arrivalByKind V) :
    ∃ (f a : κ → ℝ) (ζ : ℝ), (∀ k, 0 < f k) ∧ (∀ k, 0 < a k) ∧ 0 < ζ ∧
      SameCount V (kindEventCount f a ζ) := by
  choose f a ζ hf ha hζ hS using kindEvent_pure hB hG
  have hV : SameCount V (kindShapeCount (fun _ _ => 1) (fun k d => (f k * a k ^ d) ^ ζ k) ζ) :=
    sameCount_event hB hf ha hζ hS
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · exact ⟨f, a, 1, hf, ha, one_pos, fun _ _ lab _ _ s _ _ => (hκ.false (lab s)).elim⟩
  have hpos : ∀ k, (f k * a k ^ (1 : ℝ)) ^ ζ k ≠ 0 := fun k =>
    ((eventDiscount_mono (hf k) (ha k) (hζ k).le).1 1 zero_le_one).ne'
  have hz : ∀ k, ζ k = ζ k₀ := fun k =>
    branch_exponent (ReadsOnly.of_comp (f := id) arrivalByKind hG) (fun _ => rfl) hpos hζ
      (SameCount.onBranch (c := fun _ _ => 1) (δ := fun k d => (f k * a k ^ d) ^ ζ k) hV k k₀ k₀)
  have hK : ζ = fun _ => ζ k₀ := funext hz
  refine ⟨f, a, ζ k₀, hf, ha, hζ k₀, ?_⟩
  have e : kindShapeCount (fun _ _ => 1) (fun k d => (f k * a k ^ d) ^ ζ k) ζ =
      kindEventCount f a (ζ k₀) := by
    unfold kindEventCount
    congr 1
    funext k d
    rw [hz k]
  rw [← e]
  exact @hV

/-- **A factor per event and a rate per unit of time for each kind**: a count that reads the kinds
of the events and how long they take meets the shared axioms and reads of a goal only the kinds of
the events before it in their order, the time spent in events of each kind, and its probability, if
and only if it is `kindEventCount f a ζ` on the domain. So each kind `k` keeps a factor `f k > 0`
per event and a rate `a k > 0` per unit of time, and the exponent `ζ > 0` is the same for all kinds.

* `κ`: the kinds (implicit)
* `V`: the count

The result is the equivalence. -/
theorem kindEvent_iff (V : KindTimeCountObject κ) :
    (KindTimeBase V ∧ ReadsOnly arrivalByKind V) ↔
      ∃ (f a : κ → ℝ) (ζ : ℝ), (∀ k, 0 < f k) ∧ (∀ k, 0 < a k) ∧ 0 < ζ ∧
        SameCount V (kindEventCount f a ζ) :=
  ⟨fun ⟨hB, hG⟩ => kindEvent_form hB hG, fun ⟨_, _, ζ, hf, ha, hζ, e⟩ =>
    ⟨e.base (kindEventCount_base hf ha hζ), e.readsOnly (kindEventCount_readsOnly ζ hf ha)⟩⟩

/-- **The factors, the rates and the exponent are determined by the count**.

* `κ`: the kinds, at least one (implicit)
* `[Nonempty κ]`: there is a kind
* `f`, `f'`, `a`, `a'`, `ζ`, `ζ'`: the numbers of two such counts (implicit)
* `hf`, `hf'`, `ha`, `ha'`: the factors and the rates are positive
* `hζ`: the first exponent is positive
* `e`: the two counts agree on the domain

The result is `f = f' ∧ a = a' ∧ ζ = ζ'`. -/
theorem kindEvent_unique [Nonempty κ] {f f' a a' : κ → ℝ} {ζ ζ' : ℝ} (hf : ∀ k, 0 < f k)
    (hf' : ∀ k, 0 < f' k) (ha : ∀ k, 0 < a k) (ha' : ∀ k, 0 < a' k) (hζ : 0 < ζ)
    (e : SameCount (kindEventCount f a ζ) (kindEventCount f' a' ζ')) :
    f = f' ∧ a = a' ∧ ζ = ζ' := by
  have key : ∀ k, ζ' = ζ ∧ f k = f' k ∧ a k = a' k := by
    intro k
    have hU : AxiomG3UnitSM ((kindEventCount f a ζ).pure k) (f k * a k) ζ :=
      durShapeCount_unit (c := fun _ => 1) (δ := fun d => (f k * a k ^ d) ^ ζ)
        (mul_pos (hf k) (ha k)).le rfl (by simp only [Real.rpow_one])
    have hS : G3ShapeWith ((kindEventCount f a ζ).pure k) durDagDomainT (fun _ => 1)
        (fun d => (f' k * a' k ^ d) ^ ζ') ζ' := fun w m v r =>
      kindEventCount_shape f' a' ζ' k w m v (e.countRecD r)
    obtain rfl : ζ' = ζ := shape_exponent (mul_pos (hf k) (ha k)) hU hS
    have h : ∀ x : ℝ, 0 ≤ x → f k * a k ^ x = f' k * a' k ^ x := fun x hx => by
      have := (durShape_unique (kindEventCount_shape f a ζ' k) hS one_ne_zero
        ((eventDiscount_mono (hf k) (ha k) hζ.le).1 1 zero_le_one).ne' hx).2
      exact (Real.rpow_left_inj (mul_pos (hf k) (Real.rpow_pos_of_pos (ha k) _)).le
        (mul_pos (hf' k) (Real.rpow_pos_of_pos (ha' k) _)).le hζ.ne').1 this
    have h0 : f k = f' k := by simpa using h 0 le_rfl
    have h1 := h 1 zero_le_one
    rw [Real.rpow_one, Real.rpow_one, ← h0] at h1
    exact ⟨rfl, h0, mul_left_cancel₀ (hf k).ne' h1⟩
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  exact ⟨funext fun k => (key k).2.1, funext fun k => (key k).2.2, (key k₀).1.symm⟩

/-! ### Only the time of arrival -/

/-- the counts with one rate for all kinds read of a goal only the kinds of the events before it in
their order, the time of arrival, and its probability.

* `κ`: the kinds (implicit)
* `f`: the factors (implicit)
* `a`: the rate of all kinds (implicit)
* `ζ`: the exponent
* `hf`: the factors are positive
* `ha`: `0 < a`

The result is `ReadsOnly arrivalTime (kindEventCount f (fun _ => a) ζ)`. -/
theorem kindEventCount_arrival {f : κ → ℝ} {a : ℝ} (ζ : ℝ) (hf : ∀ k, 0 < f k) (ha : 0 < a) :
    ReadsOnly arrivalTime (kindEventCount f (fun _ => a) ζ) := by
  refine kindShapeCount_readsOnly ζ
    (fun b => ((b.1.map f).prod * a ^ b.2.1) ^ ζ * b.2.2 ^ ζ) fun g => ?_
  unfold goalWeight arrivalTime
  rw [mul_one]
  congr 1
  induction g.1 with
  | nil => simp
  | cons e l ih =>
    have hl : 0 < ((l.map Prod.fst).map f).prod := List.prod_pos fun x hx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact hf k
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih] at *
    rw [Real.rpow_add ha, ← Real.mul_rpow (mul_pos (hf _) (Real.rpow_pos_of_pos ha _)).le
      (mul_pos hl (Real.rpow_pos_of_pos ha _)).le]
    congr 1
    ring

/-- **If only the time of arrival is read, all kinds have one rate**: a count meets the shared
axioms and reads of a goal only the kinds of the events before it in their order, the whole time
until it is reached, and its probability, if and only if it is `kindEventCount f a ζ` with the same
rate `a > 0` for all kinds. Each kind still keeps a factor per event of its own.

* `κ`: the kinds (implicit)
* `V`: the count

The result is the equivalence. -/
theorem kindArrival_iff (V : KindTimeCountObject κ) :
    (KindTimeBase V ∧ ReadsOnly arrivalTime V) ↔
      ∃ (f : κ → ℝ) (a ζ : ℝ), (∀ k, 0 < f k) ∧ 0 < a ∧ 0 < ζ ∧
        SameCount V (kindEventCount f (fun _ => a) ζ) := by
  constructor
  · rintro ⟨hB, hG⟩
    have hG' : ReadsOnly arrivalByKind V := by
      refine ReadsOnly.of_comp
        (fun b : List κ × (κ →₀ ℝ) × ℝ => (b.1, b.2.1.sum fun _ t => t, b.2.2)) ?_
      have h : ((fun b : List κ × (κ →₀ ℝ) × ℝ => (b.1, b.2.1.sum fun _ t => t, b.2.2)) ∘
          arrivalByKind : KindGoal κ → List κ × ℝ × ℝ) = arrivalTime := by
        funext g
        simp only [Function.comp_apply, arrivalByKind, arrivalTime]
        congr 2
        induction g.1 with
        | nil => simp
        | cons e l ih =>
          rw [List.map_cons, List.sum_cons, Finsupp.sum_add_index' (fun _ => rfl)
            (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, ih, List.map_cons, List.sum_cons]
      rw [h]
      exact @hG
    obtain ⟨f, a, ζ, hf, ha, hζ, e⟩ := kindEvent_form hB hG'
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · exact ⟨f, 1, ζ, hf, one_pos, hζ, fun _ _ lab _ _ s _ _ => (hκ.false (lab s)).elim⟩
    have hpos : ∀ k, (f k * a k ^ (1 : ℝ)) ^ ζ ≠ 0 := fun k =>
      ((eventDiscount_mono (hf k) (ha k) hζ.le).1 1 zero_le_one).ne'
    have hz : ∀ k, a k = a k₀ := fun k => by
      have h := branch_discount hG (fun _ => rfl) hpos (fun _ => hζ)
        (SameCount.onBranch (c := fun _ _ => 1) (δ := fun k d => (f k * a k ^ d) ^ ζ) e k k k₀)
        zero_le_one le_rfl le_rfl zero_le_one
        fun p => by simp [arrivalTime]
      have hp : ∀ (k : κ) (d : ℝ), 0 < f k * a k ^ d := fun k d =>
        mul_pos (hf k) (Real.rpow_pos_of_pos (ha k) d)
      rw [← Real.mul_rpow (hp _ _).le (hp _ _).le, ← Real.mul_rpow (hp _ _).le (hp _ _).le,
        Real.rpow_left_inj (mul_pos (hp _ _) (hp _ _)).le (mul_pos (hp _ _) (hp _ _)).le hζ.ne',
        Real.rpow_one, Real.rpow_one, Real.rpow_zero, Real.rpow_zero] at h
      have h' : f k * f k₀ * (a k - a k₀) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (mul_pos (hf k) (hf k₀)).ne')
    refine ⟨f, a k₀, ζ, hf, ha k₀, hζ, ?_⟩
    rw [← funext hz]
    exact @e
  · rintro ⟨f, a, ζ, hf, ha, hζ, e⟩
    exact ⟨e.base (kindEventCount_base hf (fun _ => ha) hζ),
      e.readsOnly (kindEventCount_arrival ζ hf ha)⟩

end SafeAgents

import Trial.Power.WholeAggJoin
import Trial.Power.WholeAggRule

/-!
# Trial: groups enter an aggregate power through their values alone

The first half of the characterisation of the note's level P on profiles, for the definitions of
`WholeAggRule.lean`; the theorem is in `WholeAggForm.lean`.

* `ext`: the ratio axiom (P3) extends an aggregate to powers of any sign: raise all powers until
  none is negative, and take the amount off again. Split and separable carry over (`ext_split`,
  `ext_cons_le`).
* `ext_cons`: by (P2) every group can be replaced by one player of weight 1 whose power is the
  aggregate of the group. So a further player and a group join through their two values alone.
* **`joinLaws`**: the join of two values meets the laws of `WholeAggJoin.lean`. So a player of
  weight `ω` and power 0 has the aggregate `−(1/ξ) log₂ ω`, for one number `ξ ≠ 0`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeAgg

open WholeLow

/-! ### Powers below 0 -/

/-- raising twice is raising by the sum.

* `a`, `b`: the two amounts
* `m`: the pairs (weight, power)

The result is `raise a (raise b m) = raise (b + a) m`. -/
theorem raise_raise (a b : ℝ) (m : Multiset (ℝ × ℝ)) : raise a (raise b m) = raise (b + a) m := by
  simp only [raise, Multiset.map_map, Function.comp_def, add_assoc]

/-- raising by 0 changes nothing.

* `m`: the pairs (weight, power)

The result is `raise 0 m = m`. -/
theorem raise_zero (m : Multiset (ℝ × ℝ)) : raise 0 m = m := by
  simp only [raise, add_zero, Prod.mk.eta, Multiset.map_id']

/-- raising a group with one more player.

* `c`: the amount
* `q`: the player
* `m`: the pairs (weight, power)

The result is `raise c (q ::ₘ m) = (q.1, q.2 + c) ::ₘ raise c m`. -/
theorem raise_cons (c : ℝ) (q : ℝ × ℝ) (m : Multiset (ℝ × ℝ)) :
    raise c (q ::ₘ m) = (q.1, q.2 + c) ::ₘ raise c m := Multiset.map_cons _ _ _

/-- a raised group is a profile when no power is negative after raising.

* `m`: the pairs (weight, power) (implicit)
* `hne`: there is a player
* `hw`: the weights are positive
* `t`: the amount (implicit)
* `ht`: no power is negative after raising

The result is `IsProfile (raise t m)`. -/
theorem isProfile_raise {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hw : ∀ q ∈ m, 0 < q.1) {t : ℝ}
    (ht : ∀ q ∈ m, 0 ≤ q.2 + t) : IsProfile (raise t m) where
  ne_zero h := hne (Multiset.map_eq_zero.1 h)
  weight_pos q hq := by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact hw r hr
  power_nonneg q hq := by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact ht r hr

/-- an amount after which no power of the group is negative: the sum of the absolute values.

* `m`: the pairs (weight, power)

The result is a real that is not negative. -/
noncomputable def lift (m : Multiset (ℝ × ℝ)) : ℝ := (m.map fun q => |q.2|).sum

/-- after raising by `lift m` no power is negative.

* `m`: the pairs (weight, power) (implicit)
* `q`: a player of the group (implicit)
* `hq`: it is one

The result is `0 ≤ q.2 + lift m`. -/
theorem lift_spec {m : Multiset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ m) : 0 ≤ q.2 + lift m := by
  have h : |q.2| ≤ lift m := Multiset.single_le_sum (fun x hx => by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ hq)
  linarith [neg_abs_le q.2]

/-- **The aggregate for powers of any sign**, by the ratio axiom: raise all powers until none is
negative, and take the amount off again. A device for the proof.

* `Φ`: the aggregate on profiles
* `m`: the pairs (weight, power), of any sign

The result is a real. -/
noncomputable def ext (Φ : Multiset (ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  Φ (raise (lift m) m) - lift m

variable {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- the extension can be read at any amount after which no power is negative.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `m`: the pairs (weight, power) (implicit)
* `hne`: there is a player
* `hw`: the weights are positive
* `t`: the amount (implicit)
* `ht`: no power is negative after raising by it

The result is `ext Φ m = Φ (raise t m) - t`. -/
theorem ext_eq (h : AxiomRatio Φ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hw : ∀ q ∈ m, 0 < q.1)
    {t : ℝ} (ht : ∀ q ∈ m, 0 ≤ q.2 + t) : ext Φ m = Φ (raise t m) - t := by
  have key : ∀ s t : ℝ, s ≤ t → (∀ q ∈ m, 0 ≤ q.2 + s) →
      Φ (raise t m) = Φ (raise s m) + (t - s) := fun s t hst hs => by
    rw [← h (t - s) _ (sub_nonneg.2 hst) (isProfile_raise hne hw hs), raise_raise, add_sub_cancel]
  rw [ext]
  rcases le_total (lift m) t with hle | hle
  · rw [key _ _ hle fun q hq => lift_spec hq]
    ring
  · rw [key _ _ hle ht]
    ring

/-- on profiles the extension is the aggregate itself.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `m`: the profile (implicit)
* `hm`: it is one

The result is `ext Φ m = Φ m`. -/
theorem ext_of_profile (h : AxiomRatio Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    ext Φ m = Φ m := by
  rw [ext_eq h hm.ne_zero hm.weight_pos (t := 0) fun q hq => by
    rw [add_zero]
    exact hm.power_nonneg q hq, raise_zero, sub_zero]

/-- the ratio axiom for powers of any sign.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `m`: the pairs (weight, power) (implicit)
* `hne`: there is a player
* `hw`: the weights are positive
* `c`: the amount, of any sign

The result is `ext Φ (raise c m) = ext Φ m + c`. -/
theorem ext_raise (h : AxiomRatio Φ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0)
    (hw : ∀ q ∈ m, 0 < q.1) (c : ℝ) : ext Φ (raise c m) = ext Φ m + c := by
  have hw' : ∀ q ∈ raise c m, 0 < q.1 := fun q hq => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact hw r hr
  have ht : ∀ q ∈ raise c m, 0 ≤ q.2 + (lift m - c) := fun q hq => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    show 0 ≤ r.2 + c + (lift m - c)
    linarith [lift_spec hr]
  have hne' : raise c m ≠ 0 := fun e => hne (Multiset.map_eq_zero.1 e)
  rw [ext_eq h hne' hw' ht, raise_raise, add_sub_cancel, ext]
  ring

/-- separability for powers of any sign.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `hs`: separability
* `q`: the further player (implicit)
* `hq`: its weight is positive
* `m`, `m'`: the two groups (implicit)
* `hne`, `hne'`: they have a player
* `hw`, `hw'`: their weights are positive

The result is `ext Φ (q ::ₘ m) ≤ ext Φ (q ::ₘ m') ↔ ext Φ m ≤ ext Φ m'`. -/
theorem ext_cons_le (h : AxiomRatio Φ) (hs : AxiomSeparable Φ) {q : ℝ × ℝ} (hq : 0 < q.1)
    {m m' : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hw : ∀ r ∈ m, 0 < r.1) (hne' : m' ≠ 0)
    (hw' : ∀ r ∈ m', 0 < r.1) :
    ext Φ (q ::ₘ m) ≤ ext Φ (q ::ₘ m') ↔ ext Φ m ≤ ext Φ m' := by
  -- one amount that serves all three groups
  obtain ⟨t, ht⟩ : ∃ t, ∀ r ∈ q ::ₘ (m + m'), 0 ≤ r.2 + t := ⟨_, fun r hr => lift_spec hr⟩
  have tq : 0 ≤ q.2 + t := ht q (Multiset.mem_cons_self _ _)
  have tm : ∀ r ∈ m, 0 ≤ r.2 + t := fun r hr =>
    ht r (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inl hr)))
  have tm' : ∀ r ∈ m', 0 ≤ r.2 + t := fun r hr =>
    ht r (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inr hr)))
  have hc : ∀ {n : Multiset (ℝ × ℝ)}, (∀ r ∈ n, 0 < r.1) → (∀ r ∈ n, 0 ≤ r.2 + t) →
      ext Φ (q ::ₘ n) = Φ ((q.1, q.2 + t) ::ₘ raise t n) - t := fun {n} hn tn => by
    rw [ext_eq h (Multiset.cons_ne_zero) (fun r hr => ?_) (t := t) fun r hr => ?_, raise_cons]
    · rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact hq
      · exact hn r hr
    · rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact tq
      · exact tn r hr
  rw [hc hw tm, hc hw' tm', ext_eq h hne hw tm, ext_eq h hne' hw' tm', sub_le_sub_iff_right,
    sub_le_sub_iff_right]
  exact hs (q.1, q.2 + t) _ _ hq tq (isProfile_raise hne hw tm) (isProfile_raise hne' hw' tm')

/-- splitting a player with a power of any sign.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `hs`: the split axiom
* `ω`, `ω'`: the two weights (implicit)
* `hω`, `hω'`: they are positive
* `x`: the power

The result is `ext Φ {(ω + ω', x)} = ext Φ {(ω, x), (ω', x)}`. -/
theorem ext_split (h : AxiomRatio Φ) (hs : AxiomSplit Φ) {ω ω' : ℝ} (hω : 0 < ω) (hω' : 0 < ω')
    (x : ℝ) : ext Φ {(ω + ω', x)} = ext Φ {(ω, x), (ω', x)} := by
  have hx : 0 ≤ x + |x| := by linarith [neg_abs_le x]
  have hp : IsProfile ((ω, x + |x|) ::ₘ (ω', x + |x|) ::ₘ 0) :=
    ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact hω
      · rw [Multiset.mem_singleton.1 hq]
        exact hω', fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact hx
      · rw [Multiset.mem_singleton.1 hq]
        exact hx⟩
  have e1 : ext Φ {(ω + ω', x)} = Φ ((ω + ω', x + |x|) ::ₘ 0) - |x| :=
    ext_eq h (Multiset.singleton_ne_zero _) (t := |x|) (fun q hq => by
      rw [Multiset.mem_singleton.1 hq]
      exact add_pos hω hω') fun q hq => by
      rw [Multiset.mem_singleton.1 hq]
      exact hx
  have e2 : ext Φ {(ω, x), (ω', x)} = Φ ((ω, x + |x|) ::ₘ (ω', x + |x|) ::ₘ 0) - |x| :=
    ext_eq h Multiset.cons_ne_zero (t := |x|) (fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact hω
      · rw [Multiset.mem_singleton.1 hq]
        exact hω') fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact hx
      · rw [Multiset.mem_singleton.1 hq]
        exact hx
  rw [e1, e2, hs ω ω' (x + |x|) 0 hp]

/-! ### Groups enter through their values -/

/-- one player of weight 1 has its power as the extended aggregate, if that holds at the power 0.

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `h1`: a player of weight 1 and power 0 has the aggregate 0
* `x`: the power

The result is `ext Φ {(1, x)} = x`. -/
theorem ext_one (h : AxiomRatio Φ) (h1 : Φ {(1, 0)} = 0) (x : ℝ) : ext Φ {(1, x)} = x := by
  have h0 : IsProfile {((1 : ℝ), (0 : ℝ))} := ⟨Multiset.singleton_ne_zero _,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact one_pos,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]⟩
  have e := ext_raise h h0.ne_zero h0.weight_pos x
  rw [ext_of_profile h h0, h1, zero_add] at e
  rw [raise, Multiset.map_singleton, zero_add] at e
  exact e

/-- **The value of two groups together**: that of two players of weight 1 whose powers are the
values of the groups. A device for the proof.

* `Φ`: the aggregate on profiles
* `x`, `y`: the values of the two groups

The result is a real. -/
noncomputable def join (Φ : Multiset (ℝ × ℝ) → ℝ) (x y : ℝ) : ℝ := ext Φ {(1, x), (1, y)}

/-- **A further player enters a group through its own value and that of the group.**

* `Φ`: the aggregate on profiles (implicit)
* `h`: the ratio axiom
* `hs`: separability
* `h1`: a player of weight 1 and power 0 has the aggregate 0
* `q`: the further player (implicit)
* `hq`: its weight is positive
* `m`: the group (implicit)
* `hne`: it has a player
* `hw`: its weights are positive

The result is `ext Φ (q ::ₘ m) = join Φ (ext Φ {q}) (ext Φ m)`. -/
theorem ext_cons (h : AxiomRatio Φ) (hs : AxiomSeparable Φ) (h1 : Φ {(1, 0)} = 0) {q : ℝ × ℝ}
    (hq : 0 < q.1) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hw : ∀ r ∈ m, 0 < r.1) :
    ext Φ (q ::ₘ m) = join Φ (ext Φ {q}) (ext Φ m) := by
  have hpos : ∀ x : ℝ, ∀ r ∈ ({(1, x)} : Multiset (ℝ × ℝ)), 0 < r.1 := fun x r hr => by
    rw [Multiset.mem_singleton.1 hr]
    exact one_pos
  -- a group may be replaced by a player of weight 1 with its value
  have rep : ∀ {r : ℝ × ℝ}, 0 < r.1 → ∀ {n : Multiset (ℝ × ℝ)}, n ≠ 0 → (∀ r ∈ n, 0 < r.1) →
      ext Φ (r ::ₘ n) = ext Φ (r ::ₘ {(1, ext Φ n)}) := fun {r} hr {n} hn hnw =>
    le_antisymm
      ((ext_cons_le h hs hr hn hnw (Multiset.singleton_ne_zero _) (hpos _)).2
        (ext_one h h1 _).ge)
      ((ext_cons_le h hs hr (Multiset.singleton_ne_zero _) (hpos _) hn hnw).2
        (ext_one h h1 _).le)
  have hsq : ∀ r ∈ ({q} : Multiset (ℝ × ℝ)), 0 < r.1 := fun r hr => by
    rw [Multiset.mem_singleton.1 hr]
    exact hq
  have swap : ∀ a b : ℝ × ℝ, (a ::ₘ {b} : Multiset (ℝ × ℝ)) = b ::ₘ {a} := fun a b =>
    Multiset.cons_swap a b 0
  rw [rep hq hne hw, swap, rep one_pos (Multiset.singleton_ne_zero _) hsq, swap]
  rfl

/-- **The laws of joining hold**: the bridge to `WholeAggJoin.lean`.

* `Φ`: the aggregate on profiles (implicit)
* `hsp`: the split axiom
* `hs`: separability
* `h`: the ratio axiom
* `h1`: a player of weight 1 and power 0 has the aggregate 0

The result is `JoinLaws` of `join Φ` and of the value of one player with the power 0. -/
theorem joinLaws (hsp : AxiomSplit Φ) (hs : AxiomSeparable Φ) (h : AxiomRatio Φ)
    (h1 : Φ {(1, 0)} = 0) : JoinLaws (join Φ) fun ω => ext Φ {(ω, 0)} := by
  have swap : ∀ a b : ℝ × ℝ, ({a, b} : Multiset (ℝ × ℝ)) = {b, a} := fun a b =>
    Multiset.cons_swap a b 0
  have hpos1 : ∀ x : ℝ, ∀ r ∈ ({(1, x)} : Multiset (ℝ × ℝ)), 0 < r.1 := fun x r hr => by
    rw [Multiset.mem_singleton.1 hr]
    exact one_pos
  have hpos2 : ∀ x y : ℝ, ∀ r ∈ ({(1, x), (1, y)} : Multiset (ℝ × ℝ)), 0 < r.1 :=
    fun x y r hr => by
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact one_pos
      · exact hpos1 y r hr
  have comm : ∀ x y, join Φ x y = join Φ y x := fun x y => by rw [join, swap, join]
  -- three players of weight 1
  have three : ∀ x y z, ext Φ ((1, x) ::ₘ {(1, y), (1, z)}) = join Φ x (join Φ y z) :=
    fun x y z => by
      have e := ext_cons h hs h1 (q := (1, x)) one_pos (m := {(1, y), (1, z)})
        Multiset.cons_ne_zero (hpos2 y z)
      rw [ext_one h h1] at e
      exact e
  refine ⟨comm, fun x y z => ?_, fun x x' y => ?_, fun x y t => ?_, ?_, fun ω ω' hω hω' => ?_⟩
  · rw [comm, ← three z x y, ← three x y z]
    congr 1
    show (1, z) ::ₘ (1, x) ::ₘ (1, y) ::ₘ 0 = (1, x) ::ₘ (1, y) ::ₘ (1, z) ::ₘ 0
    rw [Multiset.cons_swap (1, z) (1, x), Multiset.cons_swap (1, z) (1, y)]
  · rw [comm x y, comm x' y]
    have e := ext_cons_le h hs (q := (1, y)) one_pos (Multiset.singleton_ne_zero (1, x)) (hpos1 x)
      (Multiset.singleton_ne_zero (1, x')) (hpos1 x')
    rw [ext_one h h1, ext_one h h1] at e
    exact e
  · have e := ext_raise h (m := {(1, x), (1, y)}) Multiset.cons_ne_zero (hpos2 x y) t
    exact e
  · exact ext_one h h1 0
  · show ext Φ {(ω + ω', 0)} = _
    rw [ext_split h hsp hω hω']
    refine ext_cons h hs h1 hω (Multiset.singleton_ne_zero _) fun r hr => ?_
    rw [Multiset.mem_singleton.1 hr]
    exact hω'

end WholeAgg

end SafeAgents

import Trial.Power.WeightedLives
import Trial.Power.WholeAggRivals

/-!
# Trial: births and deaths at one moment, who is counted

Definitions for review (plan rule 37). A population is a multiset of players `(ω, x)`: `ω > 0`
humans, a real number, who act as one, with the power `x ≥ 0` (`WeightedLives.lean`). Here
populations of different sizes are compared, so the question is what a birth or a death does.

A **version** gives a value to the humans who live at the moment, and to the number `N` of all
humans who are counted at some time, alive or not (`Version`). Comparisons are made for a fixed
`N`, among populations of at most `N` living humans (`Fits`). Four versions, side by side:

* `vTotal`: the note's aggregate power `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)` of the living;
* `vMean`: the same per human, `−(1/ξ) log₂ (∑_h ω_h 2^(−ξ I_h) / ∑_h ω_h)`;
* `vLevel`, a critical level `c`: `−∑_h ω_h (2^(−ξ I_h) − 2^(−ξ c))`, of use as a ranking;
* `vAll`: the living together with the `N − ∑_h ω_h` dead and unborn humans at a given power `z`.

The axioms, each with real numbers of humans: `AxiomMorePower`, `AxiomCommonShift` (the ranking
form of (P3)), `AxiomExistence`, `AxiomLevel`, `AxiomAddition`, `AxiomNoRepugnant`,
`AxiomNoSadistic`, `AxiomNeutralBirths`, `AxiomNoGainDeath`, `AxiomNoGainReplace`,
`AxiomEmptyNotBest`. None is required, and none of the versions is chosen.

**Theorem** (`not_level`): "more power of one player is more", "a common shift of all powers does
not change a comparison" and "there is a constant critical level" cannot hold together. In words:
a human who joins at the level `c` changes nothing, before and after everybody else gains `t`; if
the comparison with this human present is also kept when all, this human included, gain `t`, then
this human counts the same at `c` and at `c + t`.

The verdicts are in `BirthsMomentTable.lean` (each axiom) and `BirthsMomentVerdicts.lean` (the
tables of the four versions).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### Populations of different sizes -/

/-- **The number of humans** of a population, `∑_h ω_h`.

* `m`: the population

The result is a real. -/
noncomputable def size (m : Population ℝ) : ℝ := (m.map Prod.fst).sum

/-- the number of humans with one player more.

* `ω`, `x`: the player's number of humans and power
* `m`: the others

The result is that equation. -/
theorem size_cons (ω x : ℝ) (m : Population ℝ) : size ((ω, x) ::ₘ m) = ω + size m := by
  rw [size, Multiset.map_cons, Multiset.sum_cons, size]

/-- the number of humans of one player.

* `ω`, `x`: the player's number of humans and power

The result is `size {(ω, x)} = ω`. -/
theorem size_one (ω x : ℝ) : size {(ω, x)} = ω := by
  rw [size, Multiset.map_singleton, Multiset.sum_singleton]

/-- the number of humans of two populations together.

* `m`, `n`: the populations

The result is that equation. -/
theorem size_add (m n : Population ℝ) : size (m + n) = size m + size n := by
  rw [size, Multiset.map_add, Multiset.sum_add, size, size]

/-- a common shift of the powers keeps the number of humans.

* `t`: the shift
* `m`: the population

The result is `size (raise t m) = size m`. -/
theorem size_raise (t : ℝ) (m : Population ℝ) : size (raise t m) = size m := by
  rw [size, raise, Multiset.map_map]
  rfl

/-- no population has a negative number of humans.

* `m`: the population (implicit)
* `h`: positive numbers

The result is `0 ≤ size m`. -/
theorem size_nonneg {m : Population ℝ} (h : ∀ q ∈ m, 0 < q.1) : 0 ≤ size m :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    exact (h q hq).le

/-- **The living fit into `N` humans**: somebody lives, all numbers are positive, all powers are at
least 0, and at most `N` humans live.

* `N`: the number of all humans who are counted at some time, alive or not
* `m`: the living

The result is a proposition, the conjunction of the fields. -/
structure Fits (N : ℝ) (m : Population ℝ) : Prop where
  /-- somebody lives, with positive numbers and powers of at least 0 -/
  profile : IsProfile m
  /-- at most `N` humans live -/
  size_le : size m ≤ N

/-- one player more fits.

* `N`: the number of all humans (implicit)
* `ω`, `x`: the player's number of humans and power (implicit)
* `m`: the others (implicit)
* `hω`, `hx`, `hm`: positive number, power at least 0, a profile
* `h`: there is room

The result is `Fits N ((ω, x) ::ₘ m)`. -/
theorem fits_cons {N ω x : ℝ} {m : Population ℝ} (hω : 0 < ω) (hx : 0 ≤ x) (hm : IsProfile m)
    (h : ω + size m ≤ N) : Fits N ((ω, x) ::ₘ m) :=
  ⟨IsProfile.cons (q := (ω, x)) hω hx hm, by rw [size_cons]; exact h⟩

/-- one player alone fits.

* `N`: the number of all humans (implicit)
* `ω`, `x`: the player's number of humans and power (implicit)
* `hω`, `hx`: positive number, power at least 0
* `h`: there is room

The result is `Fits N {(ω, x)}`. -/
theorem fits_one {N ω x : ℝ} (hω : 0 < ω) (hx : 0 ≤ x) (h : ω ≤ N) : Fits N {(ω, x)} :=
  ⟨isProfile_singleton hω hx, by rw [size_one]; exact h⟩

/-- a part of a population that fits, fits.

* `N`: the number of all humans (implicit)
* `m`, `n`: the part and the rest (implicit)
* `h`: together they fit
* `hm`: somebody is in the part

The result is `Fits N m`. -/
theorem Fits.left {N : ℝ} {m n : Population ℝ} (h : Fits N (m + n)) (hm : m ≠ 0) : Fits N m where
  profile := ⟨hm, fun q hq => h.profile.weight_pos q (Multiset.mem_add.2 (Or.inl hq)),
    fun q hq => h.profile.power_nonneg q (Multiset.mem_add.2 (Or.inl hq))⟩
  size_le := by
    have h1 := h.size_le
    have h2 := size_nonneg fun q hq => h.profile.weight_pos q (Multiset.mem_add.2 (Or.inr hq))
    rw [size_add] at h1
    linarith

/-- without one of the players a population still fits.

* `N`: the number of all humans (implicit)
* `q`, `m`: the player and the others (implicit)
* `h`: together they fit
* `hm`: there are others

The result is `Fits N m`. -/
theorem Fits.tail {N : ℝ} {q : ℝ × ℝ} {m : Population ℝ} (h : Fits N (q ::ₘ m)) (hm : m ≠ 0) :
    Fits N m := by
  rw [← Multiset.singleton_add, add_comm] at h
  exact h.left hm

/-- a population fits if it fitted with other data of the first player, a number that is not larger
and a power of at least 0.

* `N`: the number of all humans (implicit)
* `ω`, `x`, `m`: the first player and the others (implicit)
* `h`: they fit
* `ω'`, `y`: the new data (implicit)
* `h0`, `h1`, `hy`: `0 < ω' ≤ ω` and `0 ≤ y`

The result is `Fits N ((ω', y) ::ₘ m)`. -/
theorem Fits.replace {N ω x : ℝ} {m : Population ℝ} (h : Fits N ((ω, x) ::ₘ m)) {ω' y : ℝ}
    (h0 : 0 < ω') (h1 : ω' ≤ ω) (hy : 0 ≤ y) : Fits N ((ω', y) ::ₘ m) where
  profile := ⟨Multiset.cons_ne_zero,
    Multiset.forall_mem_cons.2 ⟨h0, (Multiset.forall_mem_cons.1 h.profile.weight_pos).2⟩,
    Multiset.forall_mem_cons.2 ⟨hy, (Multiset.forall_mem_cons.1 h.profile.power_nonneg).2⟩⟩
  size_le := by
    have h2 := h.size_le
    rw [size_cons] at h2 ⊢
    linarith

/-! ### The versions -/

/-- **A version** of aggregate power for a changing population: the value of the living `m`, if `N`
humans are counted at some time, alive or not. -/
abbrev Version : Type := ℝ → Population ℝ → ℝ

/-- **Total**: the note's aggregate power of the living, `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`.

* `ξ`: the exponent

The result is a version; it does not read the number of all humans. -/
noncomputable def vTotal (ξ : ℝ) : Version := fun _ m => aggOf ξ m

/-- **Mean**: aggregate power per human, `vTotal + (1/ξ) log₂ ∑_h ω_h`.

* `ξ`: the exponent

The result is a version; it does not read the number of all humans. -/
noncomputable def vMean (ξ : ℝ) : Version := fun _ m => aggOf ξ m + 1 / ξ * Real.logb 2 (size m)

/-- the sum `∑_h ω_h (2^(−ξ I_h) − k)`: powerlessness, less an amount `k` for every human who lives.

* `ξ`: the exponent
* `k`: the amount; `2^(−ξ c)` for a critical level `c`, and 0 for "no level"
* `m`: the population

The result is a real; less of it is more power. -/
noncomputable def loss (ξ k : ℝ) (m : Population ℝ) : ℝ :=
  (m.map fun q => q.1 * (lowOf ξ q.2 - k)).sum

/-- **Critical level** `c`: `−∑_h ω_h (2^(−ξ I_h) − 2^(−ξ c))`.

* `ξ`: the exponent
* `c`: the level

The result is a version, of which only the order is used; it does not read the number of all
humans. -/
noncomputable def vLevel (ξ c : ℝ) : Version := fun _ m => -loss ξ (lowOf ξ c) m

/-- **All**: the note's aggregate power of all `N` humans, where those who do not live, the dead and
the unborn, have the power `z`.

* `ξ`: the exponent
* `z`: the power of a human who does not live

The result is a version. -/
noncomputable def vAll (ξ z : ℝ) : Version := fun N m => aggOf ξ ((N - size m, z) ::ₘ m)

/-! ### The axioms -/

/-- **More power of one player is more.**

* `Φ`: the version

The result is a proposition: the first player's `ω` humans have `x` or `y`, `m` are the others. -/
def AxiomMorePower (Φ : Version) : Prop := ∀ (N ω x y : ℝ) (m : Population ℝ), x < y →
  Fits N ((ω, x) ::ₘ m) → Φ N ((ω, x) ::ₘ m) < Φ N ((ω, y) ::ₘ m)

/-- **A common shift does not change a comparison**: if everybody gains the same power `t`, two
populations of any sizes compare as before. This is the ranking form of (P3), `AxiomRatio`.

* `Φ`: the version

The result is a proposition. -/
def AxiomCommonShift (Φ : Version) : Prop := ∀ (N t : ℝ) (m m' : Population ℝ), 0 ≤ t →
  Fits N m → Fits N m' → (Φ N (raise t m) ≤ Φ N (raise t m') ↔ Φ N m ≤ Φ N m')

/-- **Existence independence**: a further population `n`, the same on both sides, does not change a
comparison, whatever the sizes.

* `Φ`: the version

The result is a proposition. -/
def AxiomExistence (Φ : Version) : Prop := ∀ (N : ℝ) (m m' n : Population ℝ), m ≠ 0 → m' ≠ 0 →
  Fits N (m + n) → Fits N (m' + n) → (Φ N (m + n) ≤ Φ N (m' + n) ↔ Φ N m ≤ Φ N m')

/-- `c` is a critical level: the birth of any number of humans with the power `c` leaves the value
unchanged, whoever lives already.

* `c`: the level
* `Φ`: the version

The result is a proposition. -/
def IsLevel (c : ℝ) (Φ : Version) : Prop := ∀ (N ω : ℝ) (m : Population ℝ), m ≠ 0 →
  Fits N ((ω, c) ::ₘ m) → Φ N ((ω, c) ::ₘ m) = Φ N m

/-- **A constant critical level**: one power of at least 0 is a critical level for all populations.

* `Φ`: the version

The result is a proposition. -/
def AxiomLevel (Φ : Version) : Prop := ∃ c, 0 ≤ c ∧ IsLevel c Φ

/-- **Mere addition**: from some power `c` on, a birth does not lower the value; `c` is the same for
all populations.

* `Φ`: the version

The result is a proposition. -/
def AxiomAddition (Φ : Version) : Prop := ∃ c, ∀ (N ω x : ℝ) (m : Population ℝ), c ≤ x → m ≠ 0 →
  Fits N ((ω, x) ::ₘ m) → Φ N m ≤ Φ N ((ω, x) ::ₘ m)

/-- **No repugnant conclusion**, above the level `b`: it is not the case that every population of
equals `(n, x)` counts less than some population, at least as large, of humans with any given
power `x' > b`, however close to `b`.

* `b`: the level just above which a power is called small
* `Φ`: the version

The result is a proposition: `k` is the size of the larger population, `N` leaves room for it. -/
def AxiomNoRepugnant (b : ℝ) (Φ : Version) : Prop := ¬ ∀ n x x' : ℝ, 0 < n → 0 ≤ x → b < x' →
  ∃ k N : ℝ, n ≤ k ∧ k ≤ N ∧ Φ N {(n, x)} < Φ N {(k, x')}

/-- **No sadistic conclusion**, for the level `b`: to add humans `a` who all have less than `b`
never counts more than to add humans `d` who all have more than `b`, to the same `m`.

* `b`: the level that separates the two kinds of additions
* `Φ`: the version

The result is a proposition. For `b = 0` it is empty, since no power is below 0. -/
def AxiomNoSadistic (b : ℝ) (Φ : Version) : Prop := ∀ (N : ℝ) (m a d : Population ℝ), m ≠ 0 →
  a ≠ 0 → d ≠ 0 → Fits N (m + a) → Fits N (m + d) → (∀ q ∈ a, q.2 < b) → (∀ q ∈ d, b < q.2) →
  Φ N (m + a) ≤ Φ N (m + d)

/-- **Neutral births**: a birth leaves the value unchanged, whatever power the newborn have.

* `Φ`: the version

The result is a proposition. -/
def AxiomNeutralBirths (Φ : Version) : Prop := ∀ (N ω x : ℝ) (m : Population ℝ), m ≠ 0 →
  Fits N ((ω, x) ::ₘ m) → Φ N ((ω, x) ::ₘ m) = Φ N m

/-- **No gain from a death**, at one moment: taking away humans does not raise the value, neither a
whole player nor a part of one.

* `Φ`: the version

The result is a proposition, the conjunction of the fields. -/
structure AxiomNoGainDeath (Φ : Version) : Prop where
  /-- without the `ω` humans of a player, the value is not higher -/
  whole : ∀ (N ω x : ℝ) (m : Population ℝ), m ≠ 0 → Fits N ((ω, x) ::ₘ m) →
    Φ N m ≤ Φ N ((ω, x) ::ₘ m)
  /-- without `b` of the `a + b` humans of a player, the value is not higher -/
  part : ∀ (N a b x : ℝ) (m : Population ℝ), 0 < a → 0 < b → Fits N ((a + b, x) ::ₘ m) →
    Φ N ((a, x) ::ₘ m) ≤ Φ N ((a + b, x) ::ₘ m)

/-- **No gain from a replacement**, at one moment: `ω` humans with the power `y`, who are born, in
the place of `ω` humans with the power `x`, who die, do not raise the value.

* `Φ`: the version

The result is a proposition. -/
def AxiomNoGainReplace (Φ : Version) : Prop := ∀ (N ω x y : ℝ) (m : Population ℝ), 0 ≤ y →
  Fits N ((ω, x) ::ₘ m) → Φ N ((ω, y) ::ₘ m) ≤ Φ N ((ω, x) ::ₘ m)

/-- **The empty population is not the best**: some population with somebody alive has a higher value
than the one in which nobody lives.

* `e`: the value where nobody lives, for each number of all humans; it can be `⊤`
* `Φ`: the version

The result is a proposition. -/
def AxiomEmptyNotBest (e : ℝ → WithTop ℝ) (Φ : Version) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ m, Fits N m ∧ e N < (Φ N m : WithTop ℝ)

/-! ### What follows for every version -/

/-- one human with the power 0, and one more with the power `x`, fit into two.

* `x`, `y`: the powers (implicit)
* `hx`, `hy`: they are at least 0

The result is `Fits 2 ((1, x) ::ₘ {(1, y)})`. -/
theorem fits_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Fits 2 ((1, x) ::ₘ {(1, y)}) :=
  fits_cons one_pos hx (isProfile_singleton one_pos hy) (by rw [size_one]; norm_num)

/-- (P3) for the values implies its form for the ranking.

* `Φ`: the version (implicit)
* `h`: it meets (P3) on the populations that fit

The result is `AxiomCommonShift Φ`. -/
theorem commonShift_of_ratio {Φ : Version} (h : ∀ (N t : ℝ) (m : Population ℝ), 0 ≤ t →
    Fits N m → Φ N (raise t m) = Φ N m + t) : AxiomCommonShift Φ :=
  fun N t m m' ht hm hm' => by rw [h N t m ht hm, h N t m' ht hm', add_le_add_iff_right]

/-- **A common shift, strict increase and a constant critical level cannot hold together.** Proof:
if `c` is a critical level, one human at `c` changes nothing beside one human with the power 0.
By the common shift by 1, a human at `c + 1` changes nothing beside a human with the power 1.
But neither does a human at `c`; so this human counts the same at `c` and at `c + 1`, against
strict increase.

* `Φ`: the version (implicit)
* `h1`: more power of one player is more
* `h2`: a common shift does not change a comparison; it is enough to have (P3)

The result is `¬ AxiomLevel Φ`. -/
theorem not_level {Φ : Version} (h1 : AxiomMorePower Φ) (h2 : AxiomCommonShift Φ) :
    ¬ AxiomLevel Φ := by
  rintro ⟨c, hc, h⟩
  have hr : raise 1 ({(1, 0)} : Population ℝ) = {(1, 1)} := by
    rw [raise, Multiset.map_singleton, zero_add]
  have hne : ∀ q : ℝ × ℝ, ({q} : Population ℝ) ≠ 0 := Multiset.singleton_ne_zero
  have f1 : Fits 2 ((1, c) ::ₘ {(1, 0)}) := fits_two hc le_rfl
  have f2 : Fits 2 ((1, c) ::ₘ {(1, 1)}) := fits_two hc zero_le_one
  have e1 := h 2 1 _ (hne _) f1
  have e2 := h 2 1 _ (hne _) f2
  have e3 := (h2 2 1 _ _ zero_le_one f1 (f1.tail (hne _))).2 e1.le
  have e4 := (h2 2 1 _ _ zero_le_one (f1.tail (hne _)) f1).2 e1.ge
  rw [raise_cons, hr] at e3 e4
  exact (h1 2 1 c (c + 1) {(1, 1)} (lt_add_one c) f2).ne (e2.trans (le_antisymm e4 e3))

/-- if more power of one player is more, births are not neutral: the newborn count differently at
the powers 0 and 1.

* `Φ`: the version (implicit)
* `h`: more power of one player is more

The result is `¬ AxiomNeutralBirths Φ`. -/
theorem not_neutralBirths {Φ : Version} (h : AxiomMorePower Φ) : ¬ AxiomNeutralBirths Φ :=
  fun hn => (h 2 1 0 1 {(1, 0)} one_pos (fits_two le_rfl le_rfl)).ne
    ((hn 2 1 0 _ (Multiset.singleton_ne_zero _) (fits_two le_rfl le_rfl)).trans
      (hn 2 1 1 _ (Multiset.singleton_ne_zero _) (fits_two zero_le_one le_rfl)).symm)

/-- if more power of one player is more, a replacement can raise the value: replace a human with the
power 0 by one with the power 1.

* `Φ`: the version (implicit)
* `h`: more power of one player is more

The result is `¬ AxiomNoGainReplace Φ`. -/
theorem not_noGainReplace {Φ : Version} (h : AxiomMorePower Φ) : ¬ AxiomNoGainReplace Φ :=
  fun hr => absurd (hr 2 1 0 1 {(1, 0)} zero_le_one (fits_two le_rfl le_rfl))
    (not_le.2 (h 2 1 0 1 {(1, 0)} one_pos (fits_two le_rfl le_rfl)))

/-- "no gain from a death", for whole players, is mere addition from the power 0 on.

* `Φ`: the version (implicit)
* `h`: no gain from a death

The result is `AxiomAddition Φ`. -/
theorem AxiomNoGainDeath.addition {Φ : Version} (h : AxiomNoGainDeath Φ) : AxiomAddition Φ :=
  ⟨0, fun N ω x m _ hm hF => h.whole N ω x m hm hF⟩

end Births

end SafeAgents

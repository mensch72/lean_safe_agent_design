import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Trial.Power.BirthsCriticalTime
import Trial.Power.BirthsLevelForm

/-!
# Births and deaths over time with a critical level, for all exponents

`Trial/Power/BirthsCriticalTime.lean` adds up the losses `x = ∑ ω (2^(−ξ I) − 2^(−ξ c))` of a group
with the critical level `c` over time. This is the case in which the exponent over time is the one
across humans, `η = ξ`. Here is the general case, with axioms on the loss `B` of a group that is
added up over time.

`LevelList c p B`: at one moment `B` ranks groups by the five axioms `RankEqual` and has no
compensation (`AxiomNoCompRank`), a human with the power `c` changes nothing (`HasLevel`), and
copies of all humans change no comparison over time (`AxiomLossCopies`). With two of the demands on
births and deaths this leaves exactly, up to an amount and a factor, `x^r` for a shortfall `x ≥ 0`
of those who count, and `−b |x|^r` for a surplus:

| with | who counts | theorem |
|---|---|---|
| death, own values | everybody | `level_all_iff` |
| absent, own values | who lives there | `level_there_iff` |
| absent, death | who lives now | `level_now_iff` |
| all three | nothing | `level_not_three` |

So a level leaves one number more than the note's metric: besides the exponent over time `η = r ξ`
the number `b > 0`, how much a surplus counts against a shortfall.

**Near the level** a small change of the power of a group at the level `c > 0` counts for nothing in
the first order if `η > ξ`, and more than in any proportion if `η < ξ` (`level_near`). Only for
`η = ξ` and `b = 1` it counts in proportion, and gains count as losses do (`level_small_iff`). Then
the long-term value is the mean of the discounted sums, as in `BirthsCriticalTime.lean`.

**The robot's soft rule** (`weigh_copies`). The note's rule weighs an action by a power of the
long-term loss that is expected after it. With a level the loss has both signs. If the odds of two
actions may depend on their losses only, and copies of all humans do not change them, then the rule
sees only on which side of the level an action leads. A soft rule with a level therefore has to read
more, for instance the number of humans.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Filter Topology

namespace Births

variable {B : SeenLoss} {p : LongPar} {c : ℝ}

/-- a factor comes out of the discounted sum.

* `S`, `F`: the situations and the course of events (implicit)
* `p`: the parameters
* `y`: what is added up
* `a`: the factor
* `s`: the situation

The result is the equation. -/
theorem longLow_mul_const {S : Type} {F : Flow S} (p : LongPar) (y : S → ℝ) (a : ℝ) (s : S) :
    longLow F p (fun x => a * y x) s = a * longLow F p y s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs, longLow_edge hs]
      ring
    · rw [longLow_step hs, longLow_step hs, ← expect_mul_left]
      refine Meas.expect_congr fun m hm => ?_
      rw [ih _ (hn ▸ F.lower s hs m hm) m.2 rfl]
      ring

/-! ### The list and the form -/

/-- **The axioms on one moment, with a critical level, and copies.**

* `c`: the level
* `p`: the parameters over time
* `B`: the loss of a group with kinds

The result is a proposition, the conjunction of the fields. -/
structure LevelList (c : ℝ) (p : LongPar) (B : SeenLoss) : Prop where
  /-- the ranking of equally many humans at one moment, where less loss is better -/
  rank : RankEqual fun m => -atOnce (true, true) B m
  /-- some losses of one human cannot be made good by gains of others -/
  noComp : AxiomNoCompRank fun m => -atOnce (true, true) B m
  /-- a human with the power `c` changes nothing -/
  level : HasLevel c B
  /-- copies of all humans change no comparison over time -/
  copies : AxiomLossCopies p B

/-- **The form**: a power of the shortfall below the level, and a multiple of the same power of the
surplus above it, up to an amount and a factor.

* `c`: the level
* `w`: who counts
* `B`: the loss of a group with kinds

The result is a proposition. -/
def LevelForm (c : ℝ) (w : SeenKind → Bool) (B : SeenLoss) : Prop :=
  ∃ ξ r A b B₀, 0 < ξ ∧ 0 < r ∧ 0 < A ∧ 0 < b ∧ ∀ g, IsKindGroup (true, true) g →
    B g = B₀ + A * signedPow r b (loss ξ (lowOf ξ c) (countedOf w g))

/-- **Copies multiply the long-term value**, counted from that of a group at the level, by a power
of their number.

* `B`, `p`, `c`: the loss of a group, the parameters and the level (implicit)
* `w`, `ξ`, `r`, `A`, `b`, `B₀`: who counts, and the numbers of the form (implicit)
* `h`: `B` has the form
* `S`, `F`, `m`, `hm`: the situations, the course of events and a population (`S`, `m` implicit)
* `t`, `ht`: the number of copies, which is positive (`t` implicit)
* `s`: the situation

The result is the equation. -/
theorem lossAt_copies {w : SeenKind → Bool} {ξ r A b B₀ : ℝ}
    (h : ∀ g, IsKindGroup (true, true) g →
      B g = B₀ + A * signedPow r b (loss ξ (lowOf ξ c) (countedOf w g))) {S : Type} (F : Flow S)
    {m : Population (Life S)} (hm : Populated m) {t : ℝ} (ht : 0 < t) (s : S) :
    lossAt F p B (copies t m) s - p.κ * B₀ = t ^ r * (lossAt F p B m s - p.κ * B₀) := by
  have hg : ∀ u, seenGroup (copies t m) s u =
      (seenGroup m s u).map fun q => (q.1, t * q.2.1, q.2.2) := fun u => by
    rw [seenGroup, copies, Multiset.map_map, seenGroup, Multiset.map_map]
    rfl
  have hk : ∀ {g : Multiset (SeenKind × ℝ × ℝ)}, IsKindGroup (true, true) g →
      IsKindGroup (true, true) (g.map fun q => (q.1, t * q.2.1, q.2.2)) := fun {g} hg => by
    obtain ⟨q, hq, e⟩ := hg.some
    refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, e⟩, fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
      exact mul_pos ht (hg.pos a ha)
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
      exact hg.nonneg a ha
  have hc : ∀ g : Multiset (SeenKind × ℝ × ℝ),
      countedOf w (g.map fun q => (q.1, t * q.2.1, q.2.2)) = copies t (countedOf w g) := fun g => by
    rw [countedOf, copies, countedOf, Multiset.filter_map, Multiset.map_map, Multiset.map_map]
    rfl
  have hB : ∀ u, B (seenGroup (copies t m) s u) =
      t ^ r * B (seenGroup m s u) + (1 - t ^ r) * B₀ := fun u => by
    rw [hg, h _ (hk (hm.group s u)), h _ (hm.group s u), hc, loss_copies, signedPow_mul r b ht]
    ring
  rw [lossAt, lossFrom, longLow_congr p s fun u _ => hB u, longLow_add_const, longLow_mul_const,
    lossAt, lossFrom]
  ring

/-- **The axioms leave exactly the form**, for each rule on who counts.

* `B`, `c`: the loss of a group and the level (implicit)
* `p`: the parameters over time
* `w`, `hw`: who counts; who lives at both moments does (`w` implicit)
* `hc`: the level is not negative

The result is the equivalence. -/
theorem level_counts_iff (p : LongPar) {w : SeenKind → Bool} (hw : w (true, true) = true)
    (hc : 0 ≤ c) : LevelList c p B ∧ CountsOnly (true, true) w B ↔ LevelForm c w B := by
  constructor
  · rintro ⟨hL, hC⟩
    obtain ⟨ξ, hξ, hr⟩ := (critical_iff (fun m => -atOnce (true, true) B m) hc).1
      ⟨hL.rank, hL.noComp, fun ω m hω hm => by
        have e := hL.level (true, true) ω _ hω (isKindGroup_ofKind (true, true) hm)
        have e2 : ofKind (true, true) ((ω, c) ::ₘ m) =
            ((true, true), ω, c) ::ₘ ofKind (true, true) m := Multiset.map_cons _ _ _
        show -B (ofKind _ _) = -B (ofKind _ _)
        rw [e2, e]⟩
    obtain ⟨r, A, b, h1, h2, h3, h4⟩ := level_form hξ hc
      (fun m m' hm hm' => neg_le_neg_iff.symm.trans (hr m' m hm' hm)) hL.copies
    exact ⟨ξ, r, A, b, _, hξ, h1, h2, h3, fun g hg =>
      (hC g hg).trans (h4 _ (isProfile_countedOf hw hg))⟩
  · rintro ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, h⟩
    have h1 : ∀ m, IsProfile m → atOnce (true, true) B m =
        B₀ + A * signedPow r b (loss ξ (lowOf ξ c) m) := fun m hm => by
      rw [atOnce, h _ (isKindGroup_ofKind _ hm), countedOf_ofKind hw]
    obtain ⟨a1, a2, -⟩ := (critical_iff (fun m => -atOnce (true, true) B m) hc).2
      ⟨ξ, hξ, fun m m' hm hm' => by
        rw [neg_le_neg_iff, h1 m hm, h1 m' hm', add_le_add_iff_left, mul_le_mul_iff_right₀ hA]
        exact (signedPow_strictMono hr hb).le_iff_le⟩
    refine ⟨⟨a1, a2, fun k ω g hω hg => ?_, fun S F F' m t s ht hm => ?_⟩, fun g hg => ?_⟩
    · rw [h _ (hg.cons (q := (k, ω, c)) hω hc), h _ hg, countedOf_cons]
      split
      · rw [loss, loss, Multiset.map_cons, Multiset.sum_cons, sub_self, mul_zero, zero_add]
      · rfl
    · have e := lossAt_copies (p := p) h F hm ht s
      have e' := lossAt_copies (p := p) h F' hm ht s
      rw [← sub_le_sub_iff_right (p.κ * B₀), e, e',
        mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht r), sub_le_sub_iff_right]
    · rw [h g hg, h1 _ (isProfile_countedOf hw hg)]

/-! ### Who counts -/

/-- **An earlier death changes nothing before it, and own values suffice: everybody counts.**

* `B`, `c`: the loss of a group and the level (implicit)
* `p`: the parameters over time
* `hc`: the level is not negative

The result is the equivalence. -/
theorem level_all_iff (p : LongPar) (hc : 0 ≤ c) :
    LevelList c p B ∧ AxiomLossDeath p B ∧ AxiomLossOwn p B ↔ LevelForm c everybody B := by
  rw [← level_counts_iff p rfl hc]
  exact and_congr_right fun h => loss_all_iff p (h.level.canEqualise hc)

/-- **Who never lives again changes nothing, and own values suffice: who lives there counts.**

* `B`, `c`: the loss of a group and the level (implicit)
* `p`: the parameters over time
* `hc`: the level is not negative

The result is the equivalence. -/
theorem level_there_iff (p : LongPar) (hc : 0 ≤ c) :
    LevelList c p B ∧ AxiomLossAbsent p B ∧ AxiomLossOwn p B ↔ LevelForm c livesThere B := by
  rw [← level_counts_iff p rfl hc]
  exact and_congr_right fun h => loss_there_iff p (h.level.canEqualise hc)

/-- **Who never lives again changes nothing, and neither does an earlier death: who lives now
counts.**

* `B`, `c`: the loss of a group and the level (implicit)
* `p`: the parameters over time
* `hc`: the level is not negative

The result is the equivalence. -/
theorem level_now_iff (p : LongPar) (hc : 0 ≤ c) :
    LevelList c p B ∧ AxiomLossAbsent p B ∧ AxiomLossDeath p B ↔ LevelForm c livesNow B := by
  rw [← level_counts_iff p rfl hc]
  exact and_congr_right fun _ => loss_now_iff p B

/-- **The three demands on births and deaths contradict each other**, also with a critical level.

* `B`, `p`, `c`: the loss of a group, the parameters and the level (implicit)
* `hc`: the level is not negative
* `h`: the axioms on one moment, with the level

The result is that not all three demands hold. -/
theorem level_not_three (hc : 0 ≤ c) (h : LevelList c p B) :
    ¬ (AxiomLossAbsent p B ∧ AxiomLossDeath p B ∧ AxiomLossOwn p B) := by
  refine loss_not_three p (h.level.canEqualise hc) fun hN => ?_
  have hg : IsKindGroup (true, true) (ofKind (true, true) {(1, c)}) :=
    isKindGroup_ofKind _ (isProfile_one one_pos hc)
  have e := fun x (hx : 0 ≤ x) => hN 1 x _ one_pos hx hg
  have e' := h.level (true, true) 1 _ one_pos (isKindGroup_ofKind (true, true)
    (isProfile_one one_pos (by linarith : (0 : ℝ) ≤ c + 1)))
  have e1 := e (c + 1) (by linarith)
  have hs : ((true, true), 1, c + 1) ::ₘ ofKind (true, true) {(1, c)} =
      (((true, true), 1, c) ::ₘ ofKind (true, true) {(1, c + 1)} :
        Multiset (SeenKind × ℝ × ℝ)) := by
    rw [ofKind, ofKind, Multiset.map_singleton, Multiset.map_singleton]
    exact Multiset.cons_swap _ _ 0
  rw [hs, e'] at e1
  have hlt := h.rank.more 1 c (c + 1) one_pos hc (lt_add_one c)
  exact hlt.ne (by rw [atOnce, atOnce, e1])

/-! ### Near the level -/

/-- **Small changes count in proportion**: if humans who all have the power `c` gain or lose a
little, their loss changes in proportion, and neither for nothing.

* `c`: the level
* `B`: the loss of a group with kinds

The result is a proposition: the loss as a function of the common power of a group has a derivative
at `c`, which is not zero. -/
def AxiomSmall (c : ℝ) (B : SeenLoss) : Prop :=
  ∃ d, d ≠ 0 ∧ HasDerivAt (fun x => atOnce (true, true) B {(1, x)}) d c

/-- a power of numbers that go to zero has a limit other than zero only for the exponent zero.

* `α`, `l`: a filter on some type, which is not trivial (implicit)
* `[NeBot l]`: that it is not trivial
* `u`, `hu`: numbers that go to zero from above (`u` implicit)
* `e`, `D`, `hD`, `h`: the exponent and the limit, which is not zero (`e`, `D` implicit)

The result is `e = 0`. -/
theorem exponent_zero {α : Type} {l : Filter α} [NeBot l] {u : α → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) {e D : ℝ} (hD : D ≠ 0)
    (h : Tendsto (fun x => u x ^ e) l (𝓝 D)) : e = 0 := by
  have h0 : Tendsto u l (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ x in l, 0 < u x := hu.eventually self_mem_nhdsWithin
  have small : ∀ a : ℝ, 0 < a → Tendsto (fun x => u x ^ a) l (𝓝 0) := fun a ha => by
    have := h0.rpow_const (p := a) (Or.inr ha.le)
    rwa [Real.zero_rpow ha.ne'] at this
  rcases lt_trichotomy e 0 with he | he | he
  · have h1 := h.mul (small (-e) (neg_pos.2 he))
    rw [mul_zero] at h1
    have h2 : Tendsto (fun _ : α => (1 : ℝ)) l (𝓝 0) := h1.congr' (hp.mono fun x hx => by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero])
    exact absurd (tendsto_nhds_unique h2 tendsto_const_nhds) (zero_ne_one)
  · exact he
  · exact absurd (tendsto_nhds_unique h (small e he)) hD

/-- **The loss of one human near the level.**

* `ξ`, `c`, `hξ`: the exponent, which is positive, and the level (`ξ`, `c` implicit)

The result is a rate `q > 0` at which it falls, and that it goes to zero through other numbers than
zero. -/
theorem lowOf_near {ξ c : ℝ} (hξ : 0 < ξ) :
    (∃ q, 0 < q ∧ HasDerivAt (fun x => lowOf ξ x - lowOf ξ c) (-q) c) ∧
      Tendsto (fun x => lowOf ξ x - lowOf ξ c) (𝓝[≠] c) (𝓝[≠] 0) := by
  have hd : ∃ q, 0 < q ∧ HasDerivAt (fun x => lowOf ξ x - lowOf ξ c) (-q) c := by
    refine ⟨ξ * Real.log 2 * lowOf ξ c, by have := lowOf_pos ξ c; positivity, ?_⟩
    have h1 : HasDerivAt (fun x : ℝ => -(ξ * x)) (-ξ) c := by
      have h0 := ((hasDerivAt_id c).const_mul ξ).neg
      rw [mul_one] at h0
      exact h0
    have h2 := (h1.const_rpow two_pos).sub_const (lowOf ξ c)
    refine h2.congr_deriv ?_
    rw [lowOf]
    ring
  refine ⟨hd, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · obtain ⟨q, -, h⟩ := hd
    have := h.continuousAt.tendsto
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (lowOf_inj hξ.ne' (sub_eq_zero.1 h))

/-- **A power on each side of zero, near zero**: compared with the number itself it vanishes for
exponents above 1, and is unbounded for exponents below 1.

* `r`, `b`, `hb`: as in `signedPow`, with a positive `b` (`r`, `b` implicit)

The result is the two limits. -/
theorem signedPow_near {r b : ℝ} (hb : 0 < b) :
    (1 < r → Tendsto (fun x => signedPow r b x / x) (𝓝[≠] 0) (𝓝 0)) ∧
      (r < 1 → Tendsto (fun x => signedPow r b x / x) (𝓝[≠] 0) atTop) := by
  have he : ∀ x : ℝ, x ≠ 0 →
      signedPow r b x / x = (if 0 < x then 1 else b) * |x| ^ (r - 1) := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [(signedPow_sides r b).2 h, ite_eq_right (not_lt.2 h.le), abs_of_neg h,
        Real.rpow_sub_one (neg_pos.2 h).ne']
      field_simp
    · rw [(signedPow_sides r b).1 h.le, ite_eq_left h, abs_of_pos h, Real.rpow_sub_one h.ne',
        one_mul]
  have habs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpow : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => |x| ^ a) (𝓝[≠] 0) (𝓝 0) := fun a ha => by
    have := habs.rpow_const (p := a) (Or.inr ha.le)
    rwa [Real.zero_rpow ha.ne'] at this
  constructor
  · intro hr
    have h1 := (hpow (r - 1) (sub_pos.2 hr)).const_mul (max 1 b)
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [he x hx]
      exact mul_nonneg (by split <;> positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [he x hx]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
  · intro hr
    have h1 : Tendsto (fun x : ℝ => |x| ^ (1 - r)) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hpow _ (sub_pos.2 hr), by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.rpow_pos_of_pos (abs_pos.2 hx) _⟩
    have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (lt_min one_pos hb)
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [he x hx, Function.comp_apply, ← Real.rpow_neg (abs_nonneg _), neg_sub]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **For other exponents small changes near the level do not count in proportion.** The loss of a
group whose members all have the power `x`, less that at the level, is compared with the change
`x − c` of their power.

* `B`, `c`: the loss of a group and the level (implicit)
* `w`, `hw`: who counts; who lives at both moments does (`w` implicit)
* `hc`: the level is positive
* `ξ`, `r`, `A`, `b`, `B₀`: the numbers of the form (implicit)
* `hξ`, `hA`, `hb`: the exponent, the factor and `b` are positive
* `h`: `B` has the form

The result: for `r > 1`, that is `η > ξ`, a small change counts for nothing in the first order; for
`r < 1` it counts more than in any proportion. -/
theorem level_near {w : SeenKind → Bool} (hw : w (true, true) = true) (hc : 0 < c)
    {ξ r A b B₀ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (hb : 0 < b)
    (h : ∀ g, IsKindGroup (true, true) g →
      B g = B₀ + A * signedPow r b (loss ξ (lowOf ξ c) (countedOf w g))) :
    (1 < r → HasDerivAt (fun x => atOnce (true, true) B {(1, x)}) 0 c) ∧
      (0 < r → r < 1 → Tendsto (fun x => (atOnce (true, true) B {(1, x)} -
        atOnce (true, true) B {(1, c)}) / (x - c)) (𝓝[≠] c) atBot) := by
  obtain ⟨⟨q, hq, hφ'⟩, hφ⟩ := lowOf_near (c := c) hξ
  have hs' := hasDerivAt_iff_tendsto_slope.1 hφ'
  have hnear : ∀ᶠ x in 𝓝 c, 0 ≤ x := (eventually_gt_nhds hc).mono fun x hx => hx.le
  have h1 : ∀ x, 0 ≤ x → atOnce (true, true) B {(1, x)} =
      B₀ + A * signedPow r b (lowOf ξ x - lowOf ξ c) := fun x hx => by
    rw [atOnce, h _ (isKindGroup_ofKind _ (isProfile_one one_pos hx)), countedOf_ofKind hw, loss,
      Multiset.map_singleton, Multiset.sum_singleton, one_mul]
  have hs : 0 < r → ∀ᶠ x in 𝓝[≠] c, A * (signedPow r b (lowOf ξ x - lowOf ξ c) /
      (lowOf ξ x - lowOf ξ c)) * slope (fun x => lowOf ξ x - lowOf ξ c) c x =
        (atOnce (true, true) B {(1, x)} - atOnce (true, true) B {(1, c)}) / (x - c) := by
    intro hr
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with x hx hx0
    have hne : lowOf ξ x - lowOf ξ c ≠ 0 := fun h => hx (lowOf_inj hξ.ne' (sub_eq_zero.1 h))
    have hne' : x - c ≠ 0 := sub_ne_zero.2 hx
    rw [slope_def_field, h1 x hx0, h1 c hc.le, sub_self, (signedPow_zero_one hr b 0).1]
    field_simp
    ring
  constructor
  · intro hr
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    have e := ((((signedPow_near hb).1 hr).comp hφ).const_mul A).mul hs'
    rw [mul_zero, zero_mul] at e
    refine e.congr' ((hs (one_pos.trans hr)).mono fun x hx => ?_)
    rw [slope_def_field (f := fun x => atOnce (true, true) B {(1, x)})]
    exact hx
  · intro hr0 hr
    have e := (((signedPow_near hb).2 hr).comp hφ).const_mul_atTop hA
    exact (e.atTop_mul_neg (neg_neg_of_pos hq) hs').congr' (hs hr0)

/-- **Small changes near the level count in proportion exactly if the losses are added up**: the
exponent over time is the one across humans, and a surplus counts as much as a shortfall.

* `B`, `c`: the loss of a group and the level (implicit)
* `w`, `hw`: who counts; who lives at both moments does (`w` implicit)
* `hc`: the level is positive

The result is the equivalence: a loss of the form in which small changes count in proportion is, up
to an amount and a factor, the sum itself. -/
theorem level_small_iff {w : SeenKind → Bool} (hw : w (true, true) = true) (hc : 0 < c) :
    LevelForm c w B ∧ AxiomSmall c B ↔ ∃ ξ A B₀, 0 < ξ ∧ 0 < A ∧ ∀ g,
      IsKindGroup (true, true) g → B g = B₀ + A * loss ξ (lowOf ξ c) (countedOf w g) := by
  have hnear : ∀ᶠ x in 𝓝 c, 0 ≤ x := (eventually_gt_nhds hc).mono fun x hx => hx.le
  have hone : ∀ {ξ x : ℝ}, loss ξ (lowOf ξ c) {(1, x)} = lowOf ξ x - lowOf ξ c := fun {ξ x} => by
    rw [loss, Multiset.map_singleton, Multiset.sum_singleton, one_mul]
  constructor
  · rintro ⟨⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, h⟩, d, hd, hder⟩
    obtain ⟨⟨q, hq, hφ'⟩, -⟩ := lowOf_near (c := c) hξ
    have h1 : ∀ x, 0 ≤ x → atOnce (true, true) B {(1, x)} =
        B₀ + A * signedPow r b (lowOf ξ x - lowOf ξ c) := fun x hx => by
      rw [atOnce, h _ (isKindGroup_ofKind _ (isProfile_one one_pos hx)), countedOf_ofKind hw, hone]
    -- the two slopes, one divided by the other
    have hs := hasDerivAt_iff_tendsto_slope.1 hder
    have hs' := hasDerivAt_iff_tendsto_slope.1 hφ'
    have hR : Tendsto (fun x => signedPow r b (lowOf ξ x - lowOf ξ c) / (lowOf ξ x - lowOf ξ c))
        (𝓝[≠] c) (𝓝 (d / -q / A)) := by
      refine ((hs.div hs' (neg_ne_zero.2 hq.ne')).div_const A).congr' ?_
      filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with x hx hx0
      have hne : x - c ≠ 0 := sub_ne_zero.2 hx
      simp only [Pi.div_apply, slope_def_field, h1 x hx0, h1 c hc.le, sub_self,
        (signedPow_zero_one hr b 0).1]
      field_simp
      ring
    have hD : d / -q / A ≠ 0 := div_ne_zero (div_ne_zero hd (neg_ne_zero.2 hq.ne')) hA.ne'
    have hφ0 : Tendsto (fun x => lowOf ξ x - lowOf ξ c) (𝓝 c) (𝓝 0) := by
      have := hφ'.continuousAt.tendsto
      rwa [sub_self] at this
    -- from below the level: a shortfall
    have hL : Tendsto (fun x => lowOf ξ x - lowOf ξ c) (𝓝[<] c) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hφ0.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 ((lowOf_lt_iff hξ).2 hx)⟩
    have hRL : Tendsto (fun x => (lowOf ξ x - lowOf ξ c) ^ (r - 1)) (𝓝[<] c)
        (𝓝 (d / -q / A)) := by
      refine (hR.mono_left (nhdsWithin_mono c fun x hx => (Set.mem_Iio.1 hx).ne)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hp : 0 < lowOf ξ x - lowOf ξ c := sub_pos.2 ((lowOf_lt_iff hξ).2 hx)
      rw [(signedPow_sides r b).1 hp.le, Real.rpow_sub_one hp.ne']
    have hr1 : r = 1 := sub_eq_zero.1 (exponent_zero hL hD hRL)
    subst hr1
    have hD1 : d / -q / A = 1 := by
      refine tendsto_nhds_unique hRL (tendsto_const_nhds.congr fun x => ?_)
      rw [sub_self, Real.rpow_zero]
    -- from above the level: a surplus
    have hb1 : b = 1 := by
      rw [hD1] at hR
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
        (hR.mono_left (nhdsWithin_mono c fun x (hx : x ∈ Set.Ioi c) => (Set.mem_Ioi.1 hx).ne'))
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : lowOf ξ x - lowOf ξ c < 0 := sub_neg.2 ((lowOf_lt_iff hξ).2 hx)
      rw [(signedPow_sides 1 b).2 hn, Real.rpow_one, mul_neg, neg_neg,
        mul_div_cancel_right₀ _ hn.ne]
    subst hb1
    exact ⟨ξ, A, B₀, hξ, hA, fun g hg => by rw [h g hg, (signedPow_zero_one one_pos 1 _).2]⟩
  · rintro ⟨ξ, A, B₀, hξ, hA, h⟩
    obtain ⟨⟨q, hq, hφ'⟩, -⟩ := lowOf_near (c := c) hξ
    refine ⟨⟨ξ, 1, A, 1, B₀, hξ, one_pos, hA, one_pos, fun g hg => by
      rw [h g hg, (signedPow_zero_one one_pos 1 _).2]⟩, A * -q,
      mul_ne_zero hA.ne' (neg_ne_zero.2 hq.ne'), ?_⟩
    refine ((hφ'.const_mul A).const_add B₀).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with x hx
    rw [atOnce, h _ (isKindGroup_ofKind _ (isProfile_one one_pos hx)), countedOf_ofKind hw, hone]

/-! ### The robot's soft rule -/

/-- **A soft rule that reads only the losses sees only their signs, if copies change nothing.** Let
the robot weigh an action by `φ x`, where `x` is the long-term loss that it expects after it,
counted from that of a group at the level. By `lossAt_copies` copies of all humans multiply all
these losses by one factor. The odds of any two actions stay the same exactly if `φ` is constant on
each side of zero.

* `φ`, `hφ`: the weight, which is positive (`φ` implicit)

The result is the equivalence. -/
theorem weigh_copies {φ : ℝ → ℝ} (hφ : ∀ x, 0 < φ x) :
    (∀ t x y, 0 < t → φ (t * x) / φ (t * y) = φ x / φ y) ↔
      ∃ u v w, ∀ x, φ x = if 0 < x then u else if x = 0 then v else w := by
  constructor
  · intro h
    have h0 : ∀ t x, 0 < t → φ (t * x) = φ x := fun t x ht => by
      have e := h t x 0 ht
      rw [mul_zero] at e
      exact (div_left_inj₀ (hφ 0).ne').1 e
    refine ⟨φ 1, φ 0, φ (-1), fun x => ?_⟩
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ite_eq_right (not_lt.2 hx.le), ite_eq_right hx.ne, ← h0 (-x) (-1) (neg_pos.2 hx)]
      congr 1
      ring
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    · rw [ite_eq_left hx, ← h0 x 1 hx, mul_one]
  · rintro ⟨u, v, w, h⟩ t x y ht
    have h0 : ∀ x, φ (t * x) = φ x := fun x => by
      rw [h, h x]
      simp only [mul_pos_iff_of_pos_left ht, mul_eq_zero, ht.ne', false_or]
    rw [h0, h0]

end Births

end SafeAgents

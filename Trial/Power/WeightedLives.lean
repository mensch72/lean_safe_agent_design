import Trial.Power.WholeMetricIff

/-!
# Trial: which human lives which life, for players that stand for several humans

Definitions for review (plan rule 37). A player of a model may stand for several humans, who act as
one and fare alike; `ω > 0` is their number. The axiom "it does not matter which human lives which
life" is about humans. Read for players it has two versions, and they differ as soon as two players
stand for different numbers of humans.

A **population** (`Population X`) is a multiset of pairs `(ω, x)`: a player for `ω` humans who have
`x`. The type `X` is free: `x` can be a power at one moment, or a whole life, that is the course of
a power over all situations, with or without marks for the times before a birth and after a death.
The finite measure `humans m = ∑ ω δ_x` says how many humans have which `x`.

* `AxiomHumans`: the value depends only on how many humans have which `x`.
* `AxiomSplitPlayer`: a player for `a + b` humans counts as two players for `a` and `b` humans who
  have the same.
* **`axiomHumans_iff_split`**: the two are equivalent. (That players may be renamed together with
  their numbers is part of the word "multiset".)
* `player_eq_humans`: then a player for `n` humans counts as `n` players for one human each.
* `AxiomSwapPlayers`, the reading that forgets the numbers: two players may exchange what they have,
  whatever numbers of humans they stand for. **`not_swapPlayers`**: it contradicts "split" as soon
  as it matters, for three humans, whether one or two of them have `y` rather than `x`.
  `aggOf_swap_iff`: in the weighted metric two players with different powers may exchange them
  exactly if they stand for the same number of humans.

**On hierarchies.** `AxiomLives` asks for whole lives: if in two hierarchies with the same course of
events (`SameFlow`), but perhaps other players, the same number of humans lives each life, then
long-term power is the same. `AxiomMoments` asks more: it is enough that in every situation the same
number of humans has each power, whoever they are.

* `AxiomMoments.lives`: the second implies the first.
* **`MetricAxiomsUnit.moments`**, `MetricAxiomsUnit.lives`: every metric that meets the list of
  axioms of `WholeMetric.lean` meets both, so the weighted metric of the published note does.

No axiom is required.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Lives

variable {X Y V : Type}

/-! ### Populations -/

/-- **A population**: players, each with the number of humans it stands for and with what these
humans have.

* `X`: what a human can have: a power, or a whole life

The result is the type of such multisets of pairs. -/
abbrev Population (X : Type) : Type := Multiset (ℝ × X)

/-- every player stands for a positive number of humans.

* `X`: what a human can have (implicit)
* `m`: the population

The result is a proposition. -/
def PosNumbers (m : Population X) : Prop := ∀ q ∈ m, 0 < q.1

/-- **How many humans have which `x`**: the finite measure `∑ ω δ_x` over the players `(ω, x)`.

* `X`: what a human can have (implicit)
* `m`: the population

The result is a finite measure on `X`. -/
noncomputable def humans (m : Population X) : Meas ℝ X := (m.map fun q => q.1 • Meas.pure q.2).sum

/-- the humans of a population with one player more.

* `X`: what a human can have (implicit)
* `q`: the player
* `m`: the other players

The result is that equation. -/
theorem humans_cons (q : ℝ × X) (m : Population X) :
    humans (q ::ₘ m) = q.1 • Meas.pure q.2 + humans m := by
  simp only [humans, Multiset.map_cons, Multiset.sum_cons]

/-- positive numbers of a population with one player more.

* `X`: what a human can have (implicit)
* `q`: the player (implicit)
* `m`: the other players (implicit)

The result is the equivalence with the two parts. -/
theorem posNumbers_cons {q : ℝ × X} {m : Population X} :
    PosNumbers (q ::ₘ m) ↔ 0 < q.1 ∧ PosNumbers m := Multiset.forall_mem_cons

/-- what the humans have after everybody's `x` is read through a function.

* `X`, `Y`: what a human can have, before and after (implicit)
* `f`: the function
* `m`: the population

The result is that the measure is carried along `f`. -/
theorem humans_map (f : X → Y) (m : Population X) :
    humans (m.map fun q => (q.1, f q.2)) = Meas.map f (humans m) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [humans, Multiset.map_zero, Multiset.sum_zero, Meas.map, Finsupp.mapDomain_zero]
  | cons q m ih =>
    rw [Multiset.map_cons, humans_cons, humans_cons, ih, Meas.map, Meas.map, Finsupp.mapDomain_add,
      Finsupp.mapDomain_smul, Meas.pure, Meas.pure, Finsupp.mapDomain_single]

/-- no `x` has a negative number of humans.

* `X`: what a human can have (implicit)
* `m`: the population (implicit)
* `h`: positive numbers
* `x`: what is counted

The result is `0 ≤ humans m x`. -/
theorem humans_nonneg {m : Population X} (h : PosNumbers m) (x : X) : 0 ≤ humans m x := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp only [humans, Multiset.map_zero, Multiset.sum_zero, Finsupp.coe_zero,
      Pi.zero_apply, le_refl]
  | cons q m ih =>
    obtain ⟨h1, h2⟩ := posNumbers_cons.1 h
    rw [humans_cons, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_apply]
    refine add_nonneg ?_ (ih h2)
    split_ifs
    · rw [smul_eq_mul, mul_one]; exact h1.le
    · rw [smul_zero]

/-! ### The axioms -/

/-- **It does not matter which human has which `x`** (for review): the value depends only on how
many humans have which `x`. With a power for `x` this is anonymity at one moment, with a course of
powers it is anonymity of whole lives.

* `X`: what a human can have (implicit)
* `V`: the values (implicit)
* `Φ`: the value of a population

The result is a proposition: `m`, `m'` are two populations with positive numbers. -/
def AxiomHumans (Φ : Population X → V) : Prop :=
  ∀ m m' : Population X, PosNumbers m → PosNumbers m' → humans m = humans m' → Φ m = Φ m'

/-- **Split** (for review): a player for `a + b` humans counts as two players, for `a` and for `b`
humans, who have the same.

* `X`: what a human can have (implicit)
* `V`: the values (implicit)
* `Φ`: the value of a population

The result is a proposition: `x` is what the humans of the player have, `m` are the others. -/
def AxiomSplitPlayer (Φ : Population X → V) : Prop :=
  ∀ (a b : ℝ) (x : X) (m : Population X), 0 < a → 0 < b → PosNumbers m →
    Φ ((a + b, x) ::ₘ m) = Φ ((a, x) ::ₘ (b, x) ::ₘ m)

/-- **The reading that forgets the numbers** (for review): two players may exchange what they have,
whatever numbers of humans they stand for.

* `X`: what a human can have (implicit)
* `V`: the values (implicit)
* `Φ`: the value of a population

The result is a proposition: the players stand for `a` and `b` humans and have `x` and `y`, `m` are
the others. For `a = b` it holds for every function of a multiset. -/
def AxiomSwapPlayers (Φ : Population X → V) : Prop :=
  ∀ (a b : ℝ) (x y : X) (m : Population X), 0 < a → 0 < b → PosNumbers m →
    Φ ((a, x) ::ₘ (b, y) ::ₘ m) = Φ ((a, y) ::ₘ (b, x) ::ₘ m)

/-- players with equal numbers of humans may exchange what they have, for every value of a
population.

* `X`, `V`: what a human can have, and the values (implicit)
* `Φ`: the value of a population
* `a`: the number of humans of each of the two players
* `x`, `y`: what they have
* `m`: the other players

The result is that equation. -/
theorem swap_of_equal (Φ : Population X → V) (a : ℝ) (x y : X) (m : Population X) :
    Φ ((a, x) ::ₘ (a, y) ::ₘ m) = Φ ((a, y) ::ₘ (a, x) ::ₘ m) := by
  rw [Multiset.cons_swap]

/-! ### Anonymity among humans is "split" -/

/-- **One player for each `x` that occurs**: the population in which all humans with the same `x`
are one player.

* `X`: what a human can have (implicit)
* `μ`: how many humans have which `x`

The result is a population. -/
noncomputable def merged (μ : Meas ℝ X) : Population X := μ.support.val.map fun x => (μ x, x)

/-- the merged population of a population with positive numbers has positive numbers.

* `X`: what a human can have (implicit)
* `m`: the population (implicit)
* `h`: positive numbers

The result is `PosNumbers (merged (humans m))`. -/
theorem posNumbers_merged {m : Population X} (h : PosNumbers m) :
    PosNumbers (merged (humans m)) := fun q hq => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
  exact lt_of_le_of_ne (humans_nonneg h x) (Finsupp.mem_support_iff.1 hx).symm

/-- under "split", players who have the same can be merged step by step, whoever else is there.

* `X`, `V`: what a human can have, and the values (implicit)
* `Φ`: the value of a population (implicit)
* `hs`: it meets "split"
* `m`: the population (implicit)
* `hm`: positive numbers
* `n`: the other players
* `hn`: positive numbers

The result is `Φ (m + n) = Φ (merged (humans m) + n)`. -/
theorem merge_eq {Φ : Population X → V} (hs : AxiomSplitPlayer Φ) {m : Population X}
    (hm : PosNumbers m) (n : Population X) (hn : PosNumbers n) :
    Φ (m + n) = Φ (merged (humans m) + n) := by
  classical
  induction m using Multiset.induction_on generalizing n with
  | empty => simp only [merged, humans, Multiset.map_zero, Multiset.sum_zero, Finsupp.support_zero,
      Finset.empty_val]
  | cons q m ih =>
    obtain ⟨a, x⟩ := q
    obtain ⟨ha, hm'⟩ := posNumbers_cons.1 hm
    have ha : 0 < a := ha
    have hn' : PosNumbers ((a, x) ::ₘ n) := posNumbers_cons.2 ⟨ha, hn⟩
    rw [Multiset.cons_add, ← Multiset.add_cons, ih hm' _ hn', humans_cons]
    set μ : Meas ℝ X := humans m with hμ
    have hval : ∀ y, (a • Meas.pure x + μ : Meas ℝ X) y = (if x = y then a else 0) + μ y := by
      intro y
      rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
    by_cases hx : x ∈ μ.support
    · have hpos : 0 < μ x := posNumbers_merged hm' (μ x, x) (Multiset.mem_map_of_mem _ hx)
      have hsupp : (a • Meas.pure x + μ : Meas ℝ X).support = μ.support := by
        ext y
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hval]
        by_cases hy : x = y
        · subst hy
          rw [ite_eq_left rfl]
          exact ⟨fun _ => hpos.ne', fun _ => (add_pos ha hpos).ne'⟩
        · rw [ite_eq_right hy, zero_add]
      have hrest : (μ.support.val.erase x).map (fun y => ((a • Meas.pure x + μ : Meas ℝ X) y, y)) =
          (μ.support.val.erase x).map fun y => (μ y, y) := Multiset.map_congr rfl fun y hy => by
        have hne : x ≠ y := fun e => by
          subst e
          exact μ.support.nodup.notMem_erase hy
        rw [hval, ite_eq_right hne, zero_add]
      have e1 : merged μ = (μ x, x) ::ₘ (μ.support.val.erase x).map fun y => (μ y, y) := by
        rw [merged, ← Multiset.map_cons (fun y => (μ y, y)), Multiset.cons_erase hx]
      have e2 : merged (a • Meas.pure x + μ) =
          (a + μ x, x) ::ₘ (μ.support.val.erase x).map fun y => (μ y, y) := by
        rw [merged, hsupp, ← hrest]
        have hx' : x ∈ μ.support.val := hx
        conv_lhs => rw [← Multiset.cons_erase hx', Multiset.map_cons]
        rw [hval, ite_eq_left rfl]
      have hpr : PosNumbers ((μ.support.val.erase x).map (fun y => (μ y, y)) + n) := fun q hq => by
        rcases Multiset.mem_add.1 hq with hq | hq
        · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hq
          exact posNumbers_merged hm' (μ y, y)
            (Multiset.mem_map_of_mem _ (Multiset.mem_of_mem_erase hy))
        · exact hn q hq
      rw [e1, e2, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap,
        hs a (μ x) x _ ha hpos hpr]
    · have h0 : μ x = 0 := Finsupp.notMem_support_iff.1 hx
      have hsupp : (a • Meas.pure x + μ : Meas ℝ X).support = insert x μ.support := by
        ext y
        rw [Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.mem_support_iff, hval]
        by_cases hy : x = y
        · subst hy
          rw [ite_eq_left rfl, h0, add_zero]
          exact ⟨fun _ => Or.inl rfl, fun _ => ha.ne'⟩
        · rw [ite_eq_right hy, zero_add]
          exact ⟨Or.inr, fun h => h.resolve_left fun e => hy e.symm⟩
      have e2 : merged (a • Meas.pure x + μ) = (a, x) ::ₘ merged μ := by
        rw [merged, hsupp, Finset.insert_val_of_notMem hx, Multiset.map_cons, hval, ite_eq_left rfl,
          h0, add_zero]
        refine congrArg _ (Multiset.map_congr rfl fun y hy => ?_)
        have hne : x ≠ y := fun e => hx (e ▸ hy)
        rw [hval, ite_eq_right hne, zero_add]
      rw [e2, Multiset.cons_add, Multiset.add_cons]

/-- **Anonymity among humans is "split"**: the value of a population depends only on how many humans
have which `x` if and only if a player for `a + b` humans always counts as two players for `a` and
`b` humans who have the same.

* `X`, `V`: what a human can have, and the values (implicit)
* `Φ`: the value of a population

The result is the equivalence. -/
theorem axiomHumans_iff_split (Φ : Population X → V) : AxiomHumans Φ ↔ AxiomSplitPlayer Φ := by
  constructor
  · intro h a b x m ha hb hm
    refine h _ _ (posNumbers_cons.2 ⟨add_pos ha hb, hm⟩)
      (posNumbers_cons.2 ⟨ha, posNumbers_cons.2 ⟨hb, hm⟩⟩) ?_
    rw [humans_cons, humans_cons, humans_cons, add_smul, add_assoc]
  · intro hs m m' hm hm' e
    have h0 : PosNumbers (0 : Population X) := fun q hq => absurd hq (Multiset.notMem_zero q)
    have h1 := merge_eq hs hm 0 h0
    have h2 := merge_eq hs hm' 0 h0
    rw [add_zero] at h1 h2
    rw [h1, h2, e]

/-- **A player for `n` humans counts as `n` players for one human each**, under "split". So a value
for players of any size is fixed by its values for populations in which every human is a player.

* `X`, `V`: what a human can have, and the values (implicit)
* `Φ`: the value of a population (implicit)
* `hs`: it meets "split"
* `n`: the number of humans, less one
* `x`: what they have
* `m`: the other players
* `hm`: positive numbers

The result is that equation, for the number `n + 1`. -/
theorem player_eq_humans {Φ : Population X → V} (hs : AxiomSplitPlayer Φ) (n : ℕ) (x : X)
    (m : Population X) (hm : PosNumbers m) :
    Φ (((n : ℝ) + 1, x) ::ₘ m) = Φ (Multiset.replicate (n + 1) (1, x) + m) := by
  refine (axiomHumans_iff_split Φ).2 hs _ _ (posNumbers_cons.2 ⟨by positivity, hm⟩)
    (fun q hq => ?_) ?_
  · rcases Multiset.mem_add.1 hq with hq | hq
    · rw [Multiset.eq_of_mem_replicate hq]
      exact one_pos
    · exact hm q hq
  · rw [humans_cons, humans, humans, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, one_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl

/-! ### The reading that forgets the numbers -/

/-- **The reading that forgets the numbers contradicts "split"** as soon as it matters, for three
humans, whether one or two of them have `y` rather than `x`. Reason: by "split" a player for two
humans with `x` beside one human with `y` are two humans with `x` and one with `y`; if the two
players could exchange, they would count as one human with `x` and two with `y`.

* `X`, `V`: what a human can have, and the values (implicit)
* `Φ`: the value of a population (implicit)
* `hs`: it meets "split"
* `x`, `y`: two things that a human can have (implicit)
* `h`: two humans with `x` and one with `y` do not count as one with `x` and two with `y`

The result is `¬ AxiomSwapPlayers Φ`. -/
theorem not_swapPlayers {Φ : Population X → V} (hs : AxiomSplitPlayer Φ) {x y : X}
    (h : Φ {(1, x), (1, x), (1, y)} ≠ Φ {(1, x), (1, y), (1, y)}) : ¬ AxiomSwapPlayers Φ := by
  intro hw
  have hp : ∀ z : X, PosNumbers ({(1, z)} : Population X) := fun z q hq => by
    rw [Multiset.mem_singleton.1 hq]
    exact one_pos
  have h0 : PosNumbers (0 : Population X) := fun q hq => absurd hq (Multiset.notMem_zero q)
  refine h ?_
  have e1 := hs 1 1 x {(1, y)} one_pos one_pos (hp y)
  have e2 := hs 1 1 y {(1, x)} one_pos one_pos (hp x)
  have e3 := hw (1 + 1) 1 x y 0 (add_pos one_pos one_pos) one_pos h0
  refine (e1.symm.trans (e3.trans e2)).trans (congrArg Φ ?_)
  show ((1 : ℝ), y) ::ₘ (1, y) ::ₘ (1, x) ::ₘ 0 = (1, x) ::ₘ (1, y) ::ₘ (1, y) ::ₘ 0
  rw [Multiset.cons_swap (1, y) (1, x) 0, Multiset.cons_swap (1, y) (1, x)]

/-! ### The aggregate power of the weighted metric -/

/-- the sum in the aggregate power is a sum over humans.

* `ξ`: the exponent
* `m`: the pairs (number of humans, power)

The result is `aggLow ξ m = ∑ x, (number of humans with the power x) 2^(−ξ x)`. -/
theorem aggLow_eq_expect (ξ : ℝ) (m : Population ℝ) :
    aggLow ξ m = Meas.expect (humans m) (lowOf ξ) := by
  induction m using Multiset.induction_on with
  | empty => simp only [aggLow, humans, Multiset.map_zero, Multiset.sum_zero, Meas.expect,
      Finsupp.sum_zero_index]
  | cons q m ih =>
    have e : aggLow ξ (q ::ₘ m) = q.1 * lowOf ξ q.2 + aggLow ξ m := by
      simp only [aggLow, Multiset.map_cons, Multiset.sum_cons]
    rw [e, humans_cons, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, ih, smul_eq_mul]

/-- **The aggregate power of the weighted metric depends only on how many humans have which power.**

* `ξ`: the exponent

The result is `AxiomHumans (aggOf ξ)`. -/
theorem aggOf_humans (ξ : ℝ) : AxiomHumans (aggOf ξ) := fun m m' _ _ e => by
  rw [aggOf, aggOf, aggLow_eq_expect, aggLow_eq_expect, e]

/-- **When two players may exchange their powers** in the weighted metric: if the powers differ,
exactly when the players stand for the same number of humans.

* `ξ`: the exponent (implicit)
* `hξ`: it is not 0
* `a`, `b`: the numbers of humans of the two players (implicit)
* `ha`, `hb`: they are positive
* `x`, `y`: their powers (implicit)
* `hxy`: they differ
* `m`: the other players (implicit)
* `hm`: positive numbers

The result is the equivalence of the equality of the two aggregates with `a = b`. -/
theorem aggOf_swap_iff {ξ : ℝ} (hξ : ξ ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : ℝ}
    (hxy : x ≠ y) {m : Population ℝ} (hm : PosNumbers m) :
    aggOf ξ ((a, x) ::ₘ (b, y) ::ₘ m) = aggOf ξ ((a, y) ::ₘ (b, x) ::ₘ m) ↔ a = b := by
  have hlow : 0 ≤ aggLow ξ m := by
    rw [aggLow]
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact mul_nonneg (hm q hq).le (lowOf_pos ξ q.2).le
  have e : ∀ x y : ℝ, aggLow ξ ((a, x) ::ₘ (b, y) ::ₘ m) =
      a * lowOf ξ x + (b * lowOf ξ y + aggLow ξ m) := fun x y => by
    simp only [aggLow, Multiset.map_cons, Multiset.sum_cons]
  have hpos : ∀ x y : ℝ, 0 < a * lowOf ξ x + (b * lowOf ξ y + aggLow ξ m) := fun x y =>
    add_pos_of_pos_of_nonneg (mul_pos ha (lowOf_pos ξ x))
      (add_nonneg (mul_pos hb (lowOf_pos ξ y)).le hlow)
  constructor
  · intro h
    rw [aggOf, aggOf, e, e] at h
    have h' := congrArg (lowOf ξ) h
    rw [lowOf_levelL hξ (hpos x y), lowOf_levelL hξ (hpos y x)] at h'
    have hne : lowOf ξ x - lowOf ξ y ≠ 0 := sub_ne_zero.2 fun e => hxy (lowOf_inj hξ e)
    have h2 : (a - b) * (lowOf ξ x - lowOf ξ y) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hne)
  · rintro rfl
    exact swap_of_equal _ a x y m

/-! ### Whole lives, on hierarchies -/

variable {A Ar : Type}

/-- **The same course of events**: two hierarchies over the same situations, perhaps with other
players, in which the next step has the same law from every situation and the same situations are at
the edge.

* `H`, `H'`: the players of the two hierarchies (implicit)
* `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Hy'`: the two hierarchies

The result is a proposition, the conjunction of the fields. -/
structure SameFlow {H H' ι : Type} {St : ι → Type} (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Hy' : Hierarchy ℝ ℝ H' A Ar ι St) : Prop where
  /-- the wait and the next situation have the same law -/
  next : ∀ s, Hy'.nextLaw s = Hy.nextLaw s
  /-- the same situations are at the edge -/
  edge : ∀ s, Hy'.IsEdge s ↔ Hy.IsEdge s

/-- **The lives in a hierarchy**: for each player the number of humans it stands for and its life,
the course of its power over all situations.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy, which has the numbers `Hy.humans h`
* `I`: the power of each player in each situation

The result is a population of lives. -/
def livesOf {H ι : Type} {St : ι → Type} [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (I : H → Sit ι St → ℝ) : Population (Sit ι St → ℝ) :=
  Finset.univ.val.map fun h => (Hy.humans h, I h)

/-- the lives, read in one situation, are the profile there.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `I`: the power of each player in each situation
* `s`: the situation

The result is that equation between two populations. -/
theorem profileAt_eq_map {H ι : Type} {St : ι → Type} [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (I : H → Sit ι St → ℝ) (s : Sit ι St) :
    Hy.profileAt I s = (livesOf Hy I).map fun q => (q.1, q.2 s) := by
  rw [livesOf, Multiset.map_map]
  rfl

/-- **It does not matter which human lives which life** (for review): if two hierarchies have the
same course of events, and for every course of power the same number of humans lives it, then
long-term power is the same. The players may be others, and stand for other numbers of humans.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric

The result is a proposition: `Hy`, `Hy'` are the two hierarchies with the players `H`, `H'`, and
`Vbar`, `Vbar'`, `Lbar` the values at the edge. -/
def AxiomLives (M : HierMetric A Ar) : Prop :=
  ∀ (H H' : Type) [Fintype H] [Nonempty H] [Fintype H'] [Nonempty H'] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Hy' : Hierarchy ℝ ℝ H' A Ar ι St) (Vbar : H → Sit ι St → ℝ)
    (Vbar' : H' → Sit ι St → ℝ), MetricClass ι St Hy Vbar → MetricClass ι St Hy' Vbar' →
    SameFlow Hy Hy' →
    humans (livesOf Hy (M.I H ι St Hy Vbar)) = humans (livesOf Hy' (M.I H' ι St Hy' Vbar')) →
    ∀ Lbar, M.L H ι St Hy Vbar Lbar = M.L H' ι St Hy' Vbar' Lbar

/-- **It does not matter, in each situation, which human has which power** (for review): as
`AxiomLives`, but it is enough that in every situation, taken alone, the same number of humans has
each power. So the lives themselves may differ: two humans may change places from one situation to
the next.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric

The result is a proposition, with the variables of `AxiomLives`. -/
def AxiomMoments (M : HierMetric A Ar) : Prop :=
  ∀ (H H' : Type) [Fintype H] [Nonempty H] [Fintype H'] [Nonempty H'] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Hy' : Hierarchy ℝ ℝ H' A Ar ι St) (Vbar : H → Sit ι St → ℝ)
    (Vbar' : H' → Sit ι St → ℝ), MetricClass ι St Hy Vbar → MetricClass ι St Hy' Vbar' →
    SameFlow Hy Hy' →
    (∀ s, humans (Hy.profileAt (M.I H ι St Hy Vbar) s) =
      humans (Hy'.profileAt (M.I H' ι St Hy' Vbar') s)) →
    ∀ Lbar, M.L H ι St Hy Vbar Lbar = M.L H' ι St Hy' Vbar' Lbar

/-- anonymity in each situation implies anonymity of whole lives.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric (implicit)
* `h`: the axiom for each situation

The result is `AxiomLives M`. -/
theorem AxiomMoments.lives {M : HierMetric A Ar} (h : AxiomMoments M) : AxiomLives M :=
  fun H H' _ _ _ _ ι St Hy Hy' Vbar Vbar' hC hC' hF e Lbar =>
    h H H' ι St Hy Hy' Vbar Vbar' hC hC' hF (fun s => by
      have h1 := humans_map (fun f : Sit ι St → ℝ => f s) (livesOf Hy (M.I H ι St Hy Vbar))
      have h2 := humans_map (fun f : Sit ι St → ℝ => f s) (livesOf Hy' (M.I H' ι St Hy' Vbar'))
      rw [profileAt_eq_map, profileAt_eq_map]
      exact h1.trans ((congrArg _ e).trans h2.symm)) Lbar

/-- **Every metric that meets the list of axioms for the weighted metric is anonymous among humans
in each situation**: only the number of humans with each power counts, not who they are nor how they
are grouped into players.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `M`: the metric (implicit)
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `hM`: the metric meets the list, with a free unit of long-term power

The result is `AxiomMoments M`. -/
theorem _root_.SafeAgents.MetricAxiomsUnit.moments [Nonempty Ar] {M : HierMetric A Ar} {p₀ : ℝ}
    (hp : 0 < p₀) (hM : MetricAxiomsUnit M p₀) : AxiomMoments M := by
  intro H H' _ _ _ _ ι St Hy Hy' Vbar Vbar' hC hC' hF e Lbar
  obtain ⟨m, κ, -, -, -, -, -, -, -, hv⟩ := (WholeMetric.metricAxiomsUnit_iff hp M).1 hM
  obtain ⟨-, hI, hP, -⟩ := hv H ι St Hy Vbar hC
  obtain ⟨-, hI', hP', -⟩ := hv H' ι St Hy' Vbar' hC'
  have hpow : M.P H' ι St Hy' Vbar' = M.P H ι St Hy Vbar := by
    funext s
    have e1 := e s
    rw [hI, hI'] at e1
    rw [hP, hP']
    show levelP m.ξ Hy'.humans (fun h => Hy'.metricI m Vbar' h s) =
      levelP m.ξ Hy.humans fun h => Hy.metricI m Vbar h s
    rw [← aggOf_profileAt, ← aggOf_profileAt, aggOf, aggOf, aggLow_eq_expect, aggLow_eq_expect, e1]
  obtain ⟨R, -, hL⟩ := hM.long
  obtain ⟨h1, h2⟩ := hL H ι St Hy Vbar hC Lbar
  obtain ⟨h1', h2'⟩ := hL H' ι St Hy' Vbar' hC' Lbar
  refine eq_of_rule le_rfl R hC.timed (M.P H ι St Hy Vbar) Lbar h1 h2
    (fun s hs => h1' s ((hF.edge s).2 hs)) fun s hs => ?_
  rw [h2' s fun h => hs ((hF.edge s).1 h), hpow, Hierarchy.nextData, Hierarchy.nextData, hF.next s]

/-- **Every metric that meets the list of axioms for the weighted metric is anonymous among humans
for whole lives.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `M`: the metric (implicit)
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `hM`: the metric meets the list, with a free unit of long-term power

The result is `AxiomLives M`. -/
theorem _root_.SafeAgents.MetricAxiomsUnit.lives [Nonempty Ar] {M : HierMetric A Ar} {p₀ : ℝ}
    (hp : 0 < p₀) (hM : MetricAxiomsUnit M p₀) : AxiomLives M := (hM.moments hp).lives

end Lives

end SafeAgents

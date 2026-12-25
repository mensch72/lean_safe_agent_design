import Trial.Power.WholeLowUnit

/-!
# Trial: long-term power that may be infinite, for one move

At the edge of a hierarchy the note reads a number from outside, the powerlessness `V̄_L` that is
expected beyond the edge. Its level is the long-term power `L̄ = −(1/η) log₂ V̄_L` there. The setting
`V̄_L = 0`, no powerlessness beyond, is the value `L̄ = ∞`, and the axioms of `WholeLowRule.lean`
speak of real values only. This file states them for later values in `WithTop ℝ`, the reals with
one more value `⊤ = ∞`.

* `lowTop η`: the powerlessness `2^(−η x)` with the value 0 at `∞`; `levelTop η`, its inverse on the
  numbers `≥ 0`.
* `TopRule`, `TopAxioms`: rules for one move and the axioms (L1) to (L4), (L5′), (L6) for them. The
  later value may be `∞` in (L1) to (L3), and in (L4) a later value may be raised to `∞`. The other
  axioms speak of real later values only.
* **`topAxioms_iff`**: they hold exactly for
  `L = −(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` with `2^(−η ∞) = 0` and
  `−(1/η) log₂ 0 = ∞`, for some `η > 0`, `κ > 0` and some discount `a`. So the values at `∞` are no
  further choice: they follow from the values at real numbers.
* `topRule_eq_top_iff`: a situation has the long-term power `∞` only if the move takes no time and
  every landing has the long-term power `∞`.

How the value of a chance between 0 and `∞` is found: let `g` be the powerlessness of an even chance
of 0 and `∞`. The law `½ y + ¼ 0 + ¼ ∞` can be drawn in two ways, as an even chance of `y` and of
that chance, or as an even chance of (`y` or 0) and (`y` or `∞`). With `u = 2^(−η y)` this gives
`½ u + ½ g = ½ (½ u + ½) + ½ g u` for every `y`, so `g = ½`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-! ### Powerlessness and level with the value ∞ -/

/-- **The powerlessness of a power that may be infinite**: `2^(−η x)` for a real `x`, and 0 for `∞`.

* `η`: the exponent
* `x`: the power, a real number or `⊤`

The result is a real number, not negative. -/
noncomputable def lowTop (η : ℝ) (x : WithTop ℝ) : ℝ := WithTop.recTopCoe 0 (lowOf η) x

/-- **The level of a powerlessness that may be 0**: `−(1/η) log₂ y` for `y > 0`, and `∞` for `y = 0`.

* `η`: the exponent
* `y`: the powerlessness, not negative

The result is a real number or `⊤`. -/
noncomputable def levelTop (η y : ℝ) : WithTop ℝ :=
  if 0 < y then ((levelL η y : ℝ) : WithTop ℝ) else ⊤

/-- the powerlessness of `∞` is 0.

* `η`: the exponent

The result is `lowTop η ⊤ = 0`. -/
@[simp] theorem lowTop_top (η : ℝ) : lowTop η ⊤ = 0 := rfl

/-- on real numbers `lowTop` is `lowOf`.

* `η`: the exponent
* `x`: the power

The result is `lowTop η x = lowOf η x`. -/
@[simp] theorem lowTop_coe (η x : ℝ) : lowTop η (x : WithTop ℝ) = lowOf η x := rfl

/-- a powerlessness is not negative.

* `η`: the exponent
* `x`: the power

The result is `0 ≤ lowTop η x`. -/
theorem lowTop_nonneg (η : ℝ) (x : WithTop ℝ) : 0 ≤ lowTop η x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe x => exact (lowOf_pos η x).le

/-- only `∞` has the powerlessness 0.

* `η`: the exponent (implicit)
* `x`: the power (implicit)

The result is the equivalence. -/
theorem lowTop_pos_iff {η : ℝ} {x : WithTop ℝ} : 0 < lowTop η x ↔ x ≠ ⊤ := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x => simp [lowOf_pos]

/-- two powers with the same powerlessness are equal.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `x`, `y`: the powers (implicit)
* `h`: they have the same powerlessness

The result is `x = y`. -/
theorem lowTop_inj {η : ℝ} (hη : η ≠ 0) {x y : WithTop ℝ} (h : lowTop η x = lowTop η y) :
    x = y := by
  induction x using WithTop.recTopCoe with
  | top =>
    by_contra hy
    exact absurd h (lowTop_pos_iff.2 (Ne.symm hy)).ne
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => exact absurd h (lowOf_pos η x).ne'
    | coe y => exact congrArg _ (lowOf_inj hη h)

/-- more power is less powerlessness, also at `∞`.

* `η`: the exponent (implicit)
* `hη`: it is positive
* `x`, `y`: the powers (implicit)

The result is the equivalence of `lowTop η y < lowTop η x` and `x < y`. -/
theorem lowTop_lt_iff {η : ℝ} (hη : 0 < η) {x y : WithTop ℝ} :
    lowTop η y < lowTop η x ↔ x < y := by
  induction x using WithTop.recTopCoe with
  | top => exact ⟨fun h => absurd h (lowTop_nonneg η y).not_gt, fun h => absurd h not_top_lt⟩
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => exact ⟨fun _ => WithTop.coe_lt_top x, fun _ => lowOf_pos η x⟩
    | coe y => exact (lowOf_lt_iff hη).trans WithTop.coe_lt_coe.symm

/-- a shift of the power is a factor on the powerlessness.

* `η`: the exponent
* `x`: the power, a real number or `⊤`
* `c`: the shift

The result is `lowTop η (x + c) = lowTop η x * lowOf η c`. -/
theorem lowTop_add (η : ℝ) (x : WithTop ℝ) (c : ℝ) :
    lowTop η (x + (c : WithTop ℝ)) = lowTop η x * lowOf η c := by
  induction x using WithTop.recTopCoe with
  | top => rw [WithTop.top_add, lowTop_top, zero_mul]
  | coe x => rw [← WithTop.coe_add, lowTop_coe, lowTop_coe, lowOf_add]

/-- the level undoes to the powerlessness.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `y`: the powerlessness (implicit)
* `hy`: it is not negative

The result is `lowTop η (levelTop η y) = y`. -/
theorem lowTop_levelTop {η : ℝ} (hη : η ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    lowTop η (levelTop η y) = y := by
  rw [levelTop]
  split_ifs with h
  · exact lowOf_levelL hη h
  · exact le_antisymm hy (not_lt.1 h)

/-- a power is the level of its powerlessness.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `x`: the power

The result is `levelTop η (lowTop η x) = x`. -/
theorem levelTop_lowTop {η : ℝ} (hη : η ≠ 0) (x : WithTop ℝ) : levelTop η (lowTop η x) = x :=
  lowTop_inj hη (lowTop_levelTop hη (lowTop_nonneg η x))

/-! ### Rules for one move with later values that may be infinite -/

/-- **A rule for one move, where the later value may be infinite**: the long-term power of a situation
as a function of the present power, a real number, and of the joint law of the wait and of the
long-term power after the landing.

* `D`: the durations

The result is the type of such functions. -/
abbrev TopRule (D : Type) : Type := ℝ → Meas ℝ (D × WithTop ℝ) → WithTop ℝ

/-- **The law of one move, where the later value may be infinite**: `IsMoveLaw` for such pairs.

* `D`, `[Zero D]`, `[LE D]`: the durations, with 0 and an order (`D` implicit)
* `lam`: the law

The result is a proposition, the conjunction of the fields. -/
structure IsTopLaw {D : Type} [Zero D] [LE D] (lam : Meas ℝ (D × WithTop ℝ)) : Prop where
  /-- the law is a probability -/
  prob : Meas.IsProb lam
  /-- no wait with positive probability is negative -/
  wait_nonneg : ∀ m ∈ lam.support, 0 ≤ m.1

/-- a law with real later values as a law whose later values may be infinite.

* `D`: the durations (implicit)
* `lam`: the law

The result is the same law on the larger set of pairs. -/
noncomputable def toTop {D : Type} (lam : Meas ℝ (D × ℝ)) : Meas ℝ (D × WithTop ℝ) :=
  Meas.map (fun m => (m.1, (m.2 : WithTop ℝ))) lam

/-- **Two moves as one**, where the later value may be infinite (`twoMoves`).

* `D`, `[Add D]`: the durations, with sums (`D` implicit)
* `M`: the law of the first wait and of the law of the second move

The result is the joint law of the total wait and of the value after the second move. -/
noncomputable def twoMovesTop {D : Type} [Add D] (M : Meas ℝ (D × Meas ℝ (D × WithTop ℝ))) :
    Meas ℝ (D × WithTop ℝ) :=
  Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2

/-- **The axioms on a rule for one move whose later value may be infinite** (for review): the axioms
of `LowAxiomsUnit`. (L1) to (L3) speak of all such laws, and (L4) also of raising a later value to
`∞`. The last three speak of real later values only, so less is asked.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure TopAxioms {D : Type} [AddCommMonoid D] [PartialOrder D] (R : TopRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : ∀ (p p' : ℝ) (μ : Meas ℝ (WithTop ℝ)), Meas.IsProb μ →
    R p (Meas.map (fun x => (0, x)) μ) = R p' (Meas.map (fun x => (0, x)) μ)
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : ∀ (p : ℝ) (M : Meas ℝ (D × Meas ℝ (D × WithTop ℝ))), Meas.IsProb M →
    (∀ m ∈ M.support, 0 ≤ m.1 ∧ IsTopLaw m.2) →
    R p (twoMovesTop M) = R p (Meas.map (fun m => (m.1, R p m.2)) M)
  /-- (L3) a common shift of the present power and of all later values shifts the value; `∞ + c = ∞` -/
  shift : ∀ (p c : ℝ) (lam : Meas ℝ (D × WithTop ℝ)), IsTopLaw lam →
    R (p + c) (Meas.map (fun m => (m.1, m.2 + (c : WithTop ℝ))) lam) = R p lam + (c : WithTop ℝ)
  /-- (L4) strictly increasing in each later value, also where it is raised to `∞` -/
  monoLater : ∀ (p : ℝ) (ν : Meas ℝ (D × WithTop ℝ)) (q : ℝ) (d : D) (x y : WithTop ℝ),
    0 < q → x < y → IsTopLaw (ν + q • Meas.pure (d, x)) → IsTopLaw (ν + q • Meas.pure (d, y)) →
    R p (ν + q • Meas.pure (d, x)) < R p (ν + q • Meas.pure (d, y))
  /-- (L4) strictly increasing in the present power, for a positive wait -/
  monoPower : ∀ (p p' : ℝ) (d : D) (x : ℝ), p < p' → 0 < d →
    R p (Meas.pure (d, (x : WithTop ℝ))) < R p' (Meas.pure (d, (x : WithTop ℝ)))
  /-- (L5′) a power that never changes is its own long-term power up to a constant -/
  steady : ∃ c : ℝ, ∀ (p : ℝ) (d : D), 0 ≤ d →
    R p (Meas.pure (d, ((p + c : ℝ) : WithTop ℝ))) = ((p + c : ℝ) : WithTop ℝ)
  /-- (L6) no present power makes up for everything that comes later -/
  noComp : ∃ d : D, 0 < d ∧ ∃ x B : ℝ, ∀ p : ℝ,
    R p (Meas.pure (d, (x : WithTop ℝ))) ≤ (B : WithTop ℝ)

/-- **The powerlessness after one move**, where the later value may be infinite: the expectation of
`κ (1 − a(d)) 2^(−η p) + a(d) 2^(−η x)`, with 0 for `2^(−η ∞)`.

* `D`: the durations (implicit)
* `η`: the exponent
* `κ`: the factor on the present powerlessness
* `a`: the discount of a wait
* `p`: the present power
* `lam`: the law of the move

The result is a real number. -/
noncomputable def topMean {D : Type} (η κ : ℝ) (a : D → ℝ) (p : ℝ)
    (lam : Meas ℝ (D × WithTop ℝ)) : ℝ :=
  Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowTop η m.2

/-- **The rule of the note, where the later value may be infinite**: the level of `topMean`.

* `D`: the durations (implicit)
* `η`: the exponent
* `κ`: the factor on the present powerlessness, `1/ω_r` in the note
* `a`: the discount of a wait

The result is a rule for one move. -/
noncomputable def topRule {D : Type} (η κ : ℝ) (a : D → ℝ) : TopRule D := fun p lam =>
  levelTop η (topMean η κ a p lam)

/-! ### Laws -/

section Laws

variable {D : Type}

/-- an even chance of two outcomes.

* `α`: the outcomes (implicit)
* `x`, `y`: the two outcomes

The result is the law `½ δ_x + ½ δ_y`. -/
noncomputable def evenLaw {α : Type} (x y : α) : Meas ℝ α :=
  (1 / 2 : ℝ) • Meas.pure x + (1 / 2 : ℝ) • Meas.pure y

/-- the expectation under an even chance.

* `α`: the outcomes (implicit)
* `V`, `[AddCommGroup V]`, `[Module ℝ V]`: the values (implicit)
* `x`, `y`: the two outcomes
* `f`: the function

The result is `½ f(x) + ½ f(y)`. -/
theorem expect_evenLaw {α V : Type} [AddCommGroup V] [Module ℝ V] (x y : α) (f : α → V) :
    Meas.expect (evenLaw x y) f = (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y := by
  rw [evenLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure]

/-- an even chance is a probability.

* `α`: the outcomes (implicit)
* `x`, `y`: the two outcomes

The result is `Meas.IsProb`. -/
theorem isProb_evenLaw {α : Type} (x y : α) : Meas.IsProb (evenLaw x y) := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [evenLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
    exact add_nonneg (smul_nonneg (by norm_num) ((Meas.isProb_pure x).1 b))
      (smul_nonneg (by norm_num) ((Meas.isProb_pure y).1 b))
  · rw [Meas.mass_eq_expect, expect_evenLaw]
    norm_num

/-- the image of an even chance.

* `α`, `β`: the outcomes (implicit)
* `f`: the map
* `x`, `y`: the two outcomes

The result is the even chance of the images. -/
theorem map_evenLaw {α β : Type} (f : α → β) (x y : α) :
    Meas.map f (evenLaw x y) = evenLaw (f x) (f y) := by
  rw [evenLaw, evenLaw, Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_smul]
  exact congrArg₂ _ (congrArg _ (map_pure f x)) (congrArg _ (map_pure f y))

/-- an even chance has no other outcomes than its two.

* `α`: the outcomes (implicit)
* `x`, `y`: the two outcomes (implicit)
* `b`: an outcome (implicit)
* `hb`: it has a positive weight

The result is `b = x ∨ b = y`. -/
theorem eq_or_of_mem_evenLaw {α : Type} {x y b : α} (hb : b ∈ (evenLaw x y).support) :
    b = x ∨ b = y := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add hb) with h | h
  · exact Or.inl (eq_of_mem_support_pure (Finsupp.support_smul h))
  · exact Or.inr (eq_of_mem_support_pure (Finsupp.support_smul h))

variable [AddCommMonoid D] [PartialOrder D]

/-- a law with a sure wait is the law of a move.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `d`: the wait (implicit)
* `hd`: it is not negative
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is `IsTopLaw`. -/
theorem isTopLaw_wait {d : D} (hd : 0 ≤ d) {μ : Meas ℝ (WithTop ℝ)} (hμ : Meas.IsProb μ) :
    IsTopLaw (Meas.map (fun x => (d, x)) μ) where
  prob := hμ.map _
  wait_nonneg m hm := by
    obtain ⟨x, _, rfl⟩ := exists_of_mem_support_map hm
    exact hd

/-- a sure move is the law of a move.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is `IsTopLaw`. -/
theorem isTopLaw_pure {d : D} (hd : 0 ≤ d) (x : WithTop ℝ) :
    IsTopLaw (Meas.pure (d, x) : Meas ℝ (D × WithTop ℝ)) where
  prob := Meas.isProb_pure _
  wait_nonneg m hm := by
    rw [eq_of_mem_support_pure hm]
    exact hd

/-- a law of a move stays one if the later values are changed.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `α`: the later data before the change (implicit)
* `lam`: the law (implicit)
* `hp`: it is a probability
* `hw`: no wait is negative
* `f`: the new later value

The result is `IsTopLaw`. -/
theorem isTopLaw_map {α : Type} {lam : Meas ℝ (D × α)} (hp : Meas.IsProb lam)
    (hw : ∀ m ∈ lam.support, 0 ≤ m.1) (f : D × α → WithTop ℝ) :
    IsTopLaw (Meas.map (fun m => (m.1, f m)) lam) where
  prob := hp.map _
  wait_nonneg m hm := by
    obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
    exact hw n hn

end Laws

end WholeLow

end SafeAgents

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Counting steps on a line (first tool of the proof of Q1 for sequences)

The proof of `QuasiArithRepSeq` (`ClassicalProofsSeq.lean`) measures an interval by the number of
small steps that cover it, as Haar measure is built from covering numbers. This file has the part
that uses the order of the reals only. A step size is given by two relations on a set `S`:
`Sm a b` ("`b` is at most one step above `a`") and `Bg a b` ("`b` is at least one step above
`a`"), with the properties collected in `StepPair`.

* `covN S Sm m a b`: `m` steps, each at most one step long, lead from `a` to at least `b`;
* `packN S Bg m a b`: at least `m` full steps fit between `a` and `b`;
* `packN_le_covN`: a packing is never longer than a covering; `packN_of_not_covN`: what `m` steps
  do not cover holds `m` full steps;
* `covNum`: the least number of steps that cover; it is additive up to 2 (`covNum_add_le`,
  `add_covNum_le`).

**Status**: proved in Lean, with the standard axioms only.  The definitions are devices of the
proof.
-/

namespace SafeAgents
open Set

/-- **A step size on `S`** (a device of the proof of Q1): the relations "at most one step above"
and "at least one step above", with the properties that the counting uses.

* `S`: the set of points
* `Sm`: `Sm a b` says that `b` is at most one step above `a`
* `Bg`: `Bg a b` says that `b` is at least one step above `a`

The result is the proposition that all seven fields hold. -/
structure StepPair (S : Set ℝ) (Sm Bg : ℝ → ℝ → Prop) : Prop where
  /-- No move is at most one step. -/
  refl : ∀ a ∈ S, Sm a a
  /-- A higher start keeps "at most one step". -/
  sm_left : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ S, a ≤ a' → Sm a b → Sm a' b
  /-- A lower start keeps "at least one step". -/
  bg_left : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ S, a' ≤ a → Bg a b → Bg a' b
  /-- A higher end keeps "at least one step". -/
  bg_right : ∀ a ∈ S, ∀ b ∈ S, ∀ b' ∈ S, b ≤ b' → Bg a b → Bg a b'
  /-- A full step goes up. -/
  bg_lt : ∀ a ∈ S, ∀ b ∈ S, Bg a b → a < b
  /-- What is at most a step above `a` is not above what is at least a step above `a`. -/
  le_of : ∀ a ∈ S, ∀ c ∈ S, ∀ d ∈ S, Sm a c → Bg a d → c ≤ d
  /-- If `b` is more than a step above `a`, some point not above `b` is exactly one step above
  `a`. -/
  exact : ∀ a ∈ S, ∀ b ∈ S, ¬ Sm a b → ∃ c ∈ S, Sm a c ∧ Bg a c ∧ c ≤ b

/-- `m` steps, each at most one step long, lead from `a` to at least `b`.

* `S`, `Sm`: the points and the relation "at most one step above"
* the unnamed arguments: the number of steps, the start `a` and the end `b`

The result is that proposition. -/
def covN (S : Set ℝ) (Sm : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0, a, b => b ≤ a
  | m + 1, a, b => ∃ c ∈ S, Sm a c ∧ covN S Sm m c b

/-- at least `m` full steps, one after the other, fit between `a` and `b`.

* `S`, `Bg`: the points and the relation "at least one step above"
* the unnamed arguments: the number of steps, the start `a` and the end `b`

The result is that proposition. -/
def packN (S : Set ℝ) (Bg : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0, a, b => a ≤ b
  | m + 1, a, b => ∃ c ∈ S, packN S Bg m a c ∧ Bg c b

/-- the covering number: the least number of steps that cover `[a, b]` (0 if there is none).

* `S`, `Sm`: the points and the relation "at most one step above"
* `a`, `b`: the ends

The result is a natural number. -/
noncomputable def covNum (S : Set ℝ) (Sm : ℝ → ℝ → Prop) (a b : ℝ) : ℕ :=
  sInf {m | covN S Sm m a b}

variable {S : Set ℝ} {Sm Bg : ℝ → ℝ → Prop}

/-- a covering from `a` covers from every higher start.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `a'`, `b`: points of `S`
* `m`: a number of steps
* `h`: the properties of the step size
* `ha`, `ha'`, `haa`: `a ≤ a'` in `S`
* the last argument: a covering of `[a, b]` by `m` steps

The result is a covering of `[a', b]` by `m` steps. -/
theorem covN_left (h : StepPair S Sm Bg) {m : ℕ} {a a' b : ℝ} (ha : a ∈ S) (ha' : a' ∈ S)
    (haa : a ≤ a') : covN S Sm m a b → covN S Sm m a' b := by
  cases m with
  | zero => exact fun hb => le_trans hb haa
  | succ m => exact fun ⟨c, hc, h1, h2⟩ => ⟨c, hc, h.sm_left a ha a' ha' c hc haa h1, h2⟩

/-- any number of steps covers an end that is not above the start.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `h`: the properties of the step size
* `m`: the number of steps
* `ha`, `hb`: `a ∈ S` and `b ≤ a`

The result is a covering of `[a, b]` by `m` steps. -/
theorem covN_of_le (h : StepPair S Sm Bg) (m : ℕ) {a b : ℝ} (ha : a ∈ S) (hb : b ≤ a) :
    covN S Sm m a b := by
  induction m with
  | zero => exact hb
  | succ m ih => exact ⟨a, ha, h.refl a ha, ih⟩

/-- coverings add up.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`, `c`: points of `S`
* `h`: the properties of the step size
* `m`, `k`: the numbers of steps (implicit)
* `ha`, `hb`: `a` and `b` are in `S`
* the last two arguments: coverings of `[a, b]` by `m` and of `[b, c]` by `k` steps

The result is a covering of `[a, c]` by `m + k` steps. -/
theorem covN_add (h : StepPair S Sm Bg) {m k : ℕ} {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    covN S Sm m a b → covN S Sm k b c → covN S Sm (m + k) a c := by
  induction m generalizing a with
  | zero => rw [Nat.zero_add]; exact fun h1 h2 => covN_left h hb ha h1 h2
  | succ m ih =>
    rw [Nat.succ_add]
    exact fun ⟨d, hd, h1, h2⟩ h3 => ⟨d, hd, h1, ih hd h2 h3⟩

/-- a packing lies between its ends.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `m`: a number of steps
* `h`: the properties of the step size
* `hb`: the end `b` is in `S`
* the last argument: a packing of `m` steps in `[a, b]`

The result: `a ≤ b`. -/
theorem packN_le (h : StepPair S Sm Bg) {m : ℕ} {a b : ℝ} (hb : b ∈ S) :
    packN S Bg m a b → a ≤ b := by
  induction m generalizing b with
  | zero => exact fun h => h
  | succ m ih => exact fun ⟨c, hc, h1, h2⟩ => (ih hc h1).trans (h.bg_lt c hc b hb h2).le

/-- a packing in `[a, b]` is one in every larger interval.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `a'`, `b`, `b'`: points of `S`
* `m`: a number of steps
* `h`: the properties of the step size
* `hb`, `hb'`: the ends `b` and `b'` are in `S`
* `haa`, `hbb`: `a' ≤ a` and `b ≤ b'`
* the last argument: a packing of `m` steps in `[a, b]`

The result is a packing of `m` steps in `[a', b']`. -/
theorem packN_mono (h : StepPair S Sm Bg) {m : ℕ} {a a' b b' : ℝ} (hb : b ∈ S) (hb' : b' ∈ S)
    (haa : a' ≤ a) (hbb : b ≤ b') : packN S Bg m a b → packN S Bg m a' b' := by
  induction m generalizing b b' with
  | zero => exact fun h => haa.trans (le_trans h hbb)
  | succ m ih =>
    exact fun ⟨c, hc, h1, h2⟩ => ⟨c, hc, ih hc hc le_rfl h1, h.bg_right c hc b hb b' hb' hbb h2⟩

/-- packings add up.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`, `c`: points of `S`
* `h`: the properties of the step size
* `m`, `k`: the numbers of steps (implicit)
* `hb`, `hc`: `b` and `c` are in `S`
* the last two arguments: packings of `m` steps in `[a, b]` and of `k` steps in `[b, c]`

The result is a packing of `m + k` steps in `[a, c]`. -/
theorem packN_add (h : StepPair S Sm Bg) {m k : ℕ} {a b c : ℝ} (hb : b ∈ S) (hc : c ∈ S) :
    packN S Bg m a b → packN S Bg k b c → packN S Bg (m + k) a c := by
  induction k generalizing c with
  | zero => exact fun h1 h2 => packN_mono h hb hc le_rfl h2 h1
  | succ k ih => exact fun h1 ⟨d, hd, h2, h3⟩ => ⟨d, hd, ih hd h1 h2, h3⟩

/-- the first step of a packing.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `m`: a number of steps
* `h`: the properties of the step size
* `ha`, `hb`: the ends are in `S`
* the last argument: a packing of `m + 1` steps in `[a, b]`

The result is a point `c`, at least one step above `a`, with a packing of `m` steps in
`[c, b]`. -/
theorem packN_uncons (h : StepPair S Sm Bg) {m : ℕ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    packN S Bg (m + 1) a b → ∃ c ∈ S, Bg a c ∧ packN S Bg m c b := by
  induction m generalizing b with
  | zero => exact fun ⟨c, hc, h1, h2⟩ => ⟨b, hb, h.bg_left c hc a ha b hb h1 h2, le_refl b⟩
  | succ m ih =>
    rintro ⟨c, hc, h1, h2⟩
    obtain ⟨d, hd, h3, h4⟩ := ih hc h1
    exact ⟨d, hd, h3, c, hc, h4, h2⟩

/-- **A packing is never longer than a covering.**

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `h`: the properties of the step size
* `m`, `k`: the numbers of steps (implicit)
* `ha`, `hb`: the ends are in `S`
* the last two arguments: a packing of `m` steps in `[a, b]` and a covering by `k` steps

The result: `m ≤ k`. -/
theorem packN_le_covN (h : StepPair S Sm Bg) {m k : ℕ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    packN S Bg m a b → covN S Sm k a b → m ≤ k := by
  induction k generalizing a m with
  | zero =>
    intro h1 h2
    cases m with
    | zero => exact le_rfl
    | succ m =>
      obtain ⟨c, hc, h3, h4⟩ := packN_uncons h ha hb h1
      exact absurd ((h.bg_lt a ha c hc h3).trans_le (packN_le h hb h4)) (not_lt.2 h2)
  | succ k ih =>
    rintro h1 ⟨c, hc, h2, h3⟩
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨d, hd, h4, h5⟩ := packN_uncons h ha hb h1
      exact Nat.succ_le_succ
        (ih hc (packN_mono h hb hb (h.le_of a ha c hc d hd h2 h4) le_rfl h5) h3)

/-- **What `m` steps do not cover holds `m` full steps.**

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `h`: the properties of the step size
* `m`: the number of steps (implicit)
* `ha`, `hb`: the ends are in `S`
* the last argument: `m` steps do not cover `[a, b]`

The result is a packing of `m` steps in `[a, b]`. -/
theorem packN_of_not_covN (h : StepPair S Sm Bg) {m : ℕ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ¬ covN S Sm m a b → packN S Bg m a b := by
  induction m generalizing a with
  | zero => exact fun h1 => (not_le.1 h1).le
  | succ m ih =>
    intro h1
    have hs : ¬ Sm a b := fun h2 => h1 ⟨b, hb, h2, covN_of_le h m hb le_rfl⟩
    obtain ⟨c, hc, h2, h3, -⟩ := h.exact a ha b hb hs
    have h4 : packN S Bg 1 a c := ⟨a, ha, le_refl a, h3⟩
    have h5 := packN_add h hc hb h4 (ih hc fun h6 => h1 ⟨c, hc, h2, h6⟩)
    rwa [Nat.add_comm] at h5

/-- the covering number covers.

* `S`, `Sm`: the points and the relation "at most one step above"
* `a`, `b`: points of `S`
* `hex`: some number of steps covers `[a, b]`

The result is the covering of `[a, b]` by `covNum S Sm a b` steps. -/
theorem covN_covNum {a b : ℝ} (hex : ∃ m, covN S Sm m a b) : covN S Sm (covNum S Sm a b) a b :=
  Nat.sInf_mem (s := {m | covN S Sm m a b}) hex

/-- one step fewer than the covering number fit as full steps.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`: points of `S`
* `h`: the properties of the step size
* `ha`, `hb`, `hab`: `a ≤ b` in `S`

The result is a packing of `covNum S Sm a b - 1` steps in `[a, b]`. -/
theorem packN_covNum (h : StepPair S Sm Bg) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    packN S Bg (covNum S Sm a b - 1) a b := by
  rcases Nat.eq_zero_or_pos (covNum S Sm a b) with h0 | h0
  · rw [h0]; exact hab
  · exact packN_of_not_covN h ha hb (Nat.notMem_of_lt_sInf (Nat.sub_lt h0 one_pos))

/-- the covering number is subadditive.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`, `c`: points of `S`
* `h`: the properties of the step size
* `ha`, `hb`: `a` and `b` are in `S`
* `h1`, `h2`: some numbers of steps cover `[a, b]` and `[b, c]`

The result: `covNum a c ≤ covNum a b + covNum b c`. -/
theorem covNum_add_le (h : StepPair S Sm Bg) {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (h1 : ∃ m, covN S Sm m a b) (h2 : ∃ m, covN S Sm m b c) :
    covNum S Sm a c ≤ covNum S Sm a b + covNum S Sm b c :=
  Nat.sInf_le (covN_add h ha hb (covN_covNum h1) (covN_covNum h2))

/-- the covering number is superadditive up to 2.

* `S`, `Sm`, `Bg`: the points and the relations "at most" and "at least one step above"
* `a`, `b`, `c`: points of `S`
* `h`: the properties of the step size
* `ha`, `hb`, `hc`, `hab`, `hbc`: `a ≤ b ≤ c` in `S`
* `h3`: some number of steps covers `[a, c]`

The result: `covNum a b + covNum b c ≤ covNum a c + 2`. -/
theorem add_covNum_le (h : StepPair S Sm Bg) {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≤ b) (hbc : b ≤ c) (h3 : ∃ m, covN S Sm m a c) :
    covNum S Sm a b + covNum S Sm b c ≤ covNum S Sm a c + 2 := by
  have := packN_le_covN h ha hc
    (packN_add h hb hc (packN_covNum h ha hb hab) (packN_covNum h hb hc hbc)) (covN_covNum h3)
  omega

end SafeAgents

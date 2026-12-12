import SafeAgents.Core.Dist.FinDist

/-!
# Laws of waiting times

The family of laws of the time that a step takes (`notes/model-design.md`, Section 2.3).  Given
the move, the wait is made of *pieces*: a fixed duration `d`, any number that is not negative; a
clock of rate `Λ` (an exponential time); a clock of rate `Λ` cut off before the time `d`, with
the survival probability `s`.  Time is one real variable on a single scale for all models: no
model has a time unit of its own, and a fixed duration is not a whole number of anything
(`notes/what-belongs-where.md`, ruling 38).  A **law of a waiting time** is a finite mixture of
finite sequences of pieces: with the listed probabilities one sequence is taken, and its pieces
are waited for one after another.  The empty sequence is "no wait".

* `WaitPiece`, `WaitLaw`, and the constructions `WaitLaw.none`, `fixed`, `seq`, `mix`;
* well-formedness `WaitLaw.WF`, with the Boolean checker `WaitLaw.wfB` (`wfB_iff`);
* the change of scalars `WaitPiece.mapK`, `WaitLaw.mapK`, with `WaitLaw.wf_mapK_iff`;
* the standard weight of a metric, `WaitLaw.discount` (Section 2.7), as a definition only: the
  toy example reads it.  Its laws, and the mean duration, are not part of the core.

The world model attaches one law to every move (`EventGameForm.hold`); a metric reads the laws
only through a weight function on laws (`EventGameForm.weight`).  The type of laws is a parameter
of the event game form (ruling 48): `NoWait` and `WaitWF` are what the core asks of it, and this
family is one instance.
-/

namespace SafeAgents

namespace FinDist

variable {K α β : Type}

theorem expect_mul_const [Semiring K] (d : FinDist K α) (f : α → K) (c : K) :
    (d.expect fun a => f a * c) = d.expect f * c := by
  simp only [expect, smul_eq_mul, ← mul_assoc]
  exact List.sum_map_mul_right ..

theorem expect_const_mul [CommSemiring K] (d : FinDist K α) (f : α → K) (c : K) :
    (d.expect fun a => c * f a) = c * d.expect f := by
  simp only [mul_comm c, expect_mul_const]

/-- a weighted list is a probability exactly if its image is -/
theorem isProb_map_iff [AddMonoid K] [One K] [LE K] (d : FinDist K α) (g : α → β) :
    (d.map g).IsProb ↔ d.IsProb := by
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨fun p hp => hn (g p.1, p.2) (mem_entries_map.2 ⟨p, hp, rfl⟩), ?_⟩
    have : (d.map g).mass = d.mass := by
      simp [mass, map, List.map_map, Function.comp_def]
    rw [← this]; exact hm
  · exact fun h => h.map g

end FinDist

variable {K L : Type}

/-- a piece of a waiting time -/
inductive WaitPiece (K : Type) : Type
  /-- the fixed duration `d` -/
  | fixed (d : K)
  /-- an exponential clock of rate `rate` -/
  | clock (rate : K)
  /-- a clock of rate `rate`, given that it rings before the time `d`; `surv` is the
  probability that it does not -/
  | cut (rate : K) (d : K) (surv : K)

/-- **A law of a waiting time**: a finite mixture of finite sequences of pieces -/
abbrev WaitLaw (K : Type) : Type := FinDist K (List (WaitPiece K))

/-- change of scalars of a piece -/
def WaitPiece.mapK (φ : K → L) : WaitPiece K → WaitPiece L
  | .fixed d => .fixed (φ d)
  | .clock r => .clock (φ r)
  | .cut r d s => .cut (φ r) (φ d) (φ s)

namespace WaitLaw

/-- no wait -/
def none [One K] : WaitLaw K := FinDist.pure []

/-- the fixed duration `d` -/
def fixed [One K] (d : K) : WaitLaw K := FinDist.pure [WaitPiece.fixed d]

/-- the two waits one after another, independently -/
def seq [Mul K] (l₁ l₂ : WaitLaw K) : WaitLaw K := l₁.bind fun p => l₂.map fun q => p ++ q

/-- a mixture of laws -/
def mix [Mul K] {ι : Type} (d : FinDist K ι) (l : ι → WaitLaw K) : WaitLaw K := d.bind l

/-- change of scalars of a law -/
def mapK (φ : K → L) (l : WaitLaw K) : WaitLaw L :=
  (l.map (List.map (WaitPiece.mapK φ))).mapK φ

end WaitLaw

/-- a well-formed piece: a fixed duration that is not negative, positive rates, a positive
cut-off time for a cut clock, and a survival probability strictly between 0 and 1 -/
def WaitPiece.WF [Zero K] [One K] [Preorder K] : WaitPiece K → Prop
  | .fixed d => 0 ≤ d
  | .clock Λ => 0 < Λ
  | .cut Λ d s => 0 < Λ ∧ 0 < d ∧ 0 < s ∧ s < 1

/-- **a well-formed law**: a probability whose charged sequences have well-formed pieces -/
def WaitLaw.WF [Semiring K] [PartialOrder K] (l : WaitLaw K) : Prop :=
  l.IsProb ∧ ∀ ps, l.Charges ps → ∀ p ∈ ps, p.WF

/-! ### The Boolean checker -/

private def WaitPiece.wfB [Zero K] [One K] [LinearOrder K] : WaitPiece K → Bool
  | .fixed d => decide (0 ≤ d)
  | .clock Λ => decide (0 < Λ)
  | .cut Λ d s => decide (0 < Λ) && decide (0 < d) && decide (0 < s) && decide (s < 1)

private theorem WaitPiece.wfB_iff [Zero K] [One K] [LinearOrder K] (p : WaitPiece K) :
    p.wfB = true ↔ p.WF := by
  cases p <;> simp [WaitPiece.wfB, WaitPiece.WF, and_assoc]

/-- Boolean checker for `WaitLaw.WF` -/
def WaitLaw.wfB [Semiring K] [LinearOrder K] (l : WaitLaw K) : Bool :=
  l.isProbB && l.support.all fun ps => ps.all fun p => p.wfB

theorem WaitLaw.wfB_iff [Semiring K] [LinearOrder K] (l : WaitLaw K) : l.wfB = true ↔ l.WF := by
  simp [WaitLaw.wfB, WaitLaw.WF, FinDist.isProbB_iff, FinDist.mem_support_iff, WaitPiece.wfB_iff]

/-! ### Change of scalars -/

private theorem WaitPiece.wf_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (p : WaitPiece K) : (p.mapK φ).WF ↔ p.WF := by
  have h0 : ∀ w : K, 0 < φ w ↔ 0 < w := fun w => by rw [← map_zero φ]; exact hφ.lt_iff_lt
  have h0' : ∀ w : K, 0 ≤ φ w ↔ 0 ≤ w := fun w => by rw [← map_zero φ]; exact hφ.le_iff_le
  have h1 : ∀ w : K, φ w < 1 ↔ w < 1 := fun w => by rw [← map_one φ]; exact hφ.lt_iff_lt
  cases p <;> simp [WaitPiece.mapK, WaitPiece.WF, h0, h0', h1]

/-- **well-formedness of a law transfers** along a strictly monotone ring homomorphism, both
ways -/
theorem WaitLaw.wf_mapK_iff [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (l : WaitLaw K) : (l.mapK φ).WF ↔ l.WF := by
  have hch : ∀ qs, (l.mapK φ).Charges qs ↔
      ∃ ps, l.Charges ps ∧ ps.map (WaitPiece.mapK φ) = qs := fun qs => by
    unfold WaitLaw.mapK
    rw [FinDist.charges_mapK_iff φ (map_zero φ) hφ.injective, FinDist.charges_map_iff]
  have hpr : (l.mapK φ).IsProb ↔ l.IsProb := by
    unfold WaitLaw.mapK
    rw [FinDist.isProb_mapK_iff φ hφ, FinDist.isProb_map_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hpr.1 h1, fun ps hps p hp => ?_⟩
    exact (WaitPiece.wf_mapK_iff φ hφ p).1
      (h2 _ ((hch _).2 ⟨ps, hps, rfl⟩) _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨hpr.2 h1, fun qs hqs q hq => ?_⟩
    obtain ⟨ps, hps, rfl⟩ := (hch qs).1 hqs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (WaitPiece.wf_mapK_iff φ hφ p).2 (h2 ps hps p hp)

/-! ### A general type of laws of waiting times (ruling 48)

The event game form takes the type of the laws of waiting times as a parameter `D`
(`EventGameForm S X K D`, with the finite family `WaitLaw K` as the default), and a metric reads
a law only through a weight function `D → K`.  The core asks of `D` two things, each in a class of
its own, so that a statement asks only for what it uses: a law of no wait (`NoWait`, for the
instantaneous sub-moves) and a well-formedness predicate (`WaitWF`, for `EventGameForm.WF`).  The
finite family is one instance; another is Mathlib's probability measures on `[0, ∞)` over the real
numbers (`SafeAgents/Bridges/Mathlib.lean`). -/

/-- a type of laws of waiting times with a law of **no wait** -/
class NoWait (D : Type) where
  /-- the law of no wait -/
  noWait : D

/-- a type of laws of waiting times with a **well-formedness** predicate -/
class WaitWF (D : Type) where
  /-- the well-formed laws -/
  WF : D → Prop

/-- the finite family: no wait is the empty sequence -/
instance [One K] : NoWait (WaitLaw K) := ⟨WaitLaw.none⟩

/-- the finite family: well-formedness is `WaitLaw.WF` -/
instance [Semiring K] [PartialOrder K] : WaitWF (WaitLaw K) := ⟨WaitLaw.WF⟩

@[simp] theorem WaitLaw.noWait_eq [One K] : (NoWait.noWait : WaitLaw K) = WaitLaw.none := rfl

@[simp] theorem WaitLaw.waitWF_iff [Semiring K] [PartialOrder K] (l : WaitLaw K) :
    WaitWF.WF l ↔ l.WF := Iff.rfl

/-- well-formedness of a law of the finite family is decidable over a linear order -/
instance WaitLaw.decWaitWF [Semiring K] [LinearOrder K] :
    DecidablePred (WaitWF.WF : WaitLaw K → Prop) :=
  fun l => decidable_of_iff _ (WaitLaw.wfB_iff l)

/-! ### The standard weight (Section 2.7), as a definition

`discount ω χ` is the weight function of a metric with the rate `ω`, where `χ d` stands for the
factor of the fixed duration `d`: over the real numbers it is `exp (-(ω * d))`.  A general field
has no exponential function, so the factors are given beside the rate; that they belong to the
rate is a statement about the real numbers.  The weight is multiplicative: a sequence gets the
product of the weights of its pieces, a mixture the average. -/

/-- the multiplicative weight function on laws generated by a weight of pieces -/
def WaitLaw.weightOf [CommSemiring K] (w : WaitPiece K → K) (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map w).prod

/-- the standard weight of a piece, at the rate `ω` with the factor `χ d` of a fixed duration
`d` -/
def WaitPiece.discount [Field K] (ω : K) (χ : K → K) : WaitPiece K → K
  | .fixed d => χ d
  | .clock Λ => Λ / (Λ + ω)
  | .cut Λ d s => Λ / (Λ + ω) * ((1 - s * χ d) / (1 - s))

/-- **the standard weight of a law** -/
def WaitLaw.discount [Field K] (ω : K) (χ : K → K) : WaitLaw K → K :=
  WaitLaw.weightOf (WaitPiece.discount ω χ)

end SafeAgents

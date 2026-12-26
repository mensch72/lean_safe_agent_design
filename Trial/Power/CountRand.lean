import SafeAgents.Power.Axioms.CountDuration
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Trial: The count where a move takes a random time: two rules, each from its own axiom

Step G5 of `notes/phase-a-g-semimarkov.md`, Section 5.5, on the rule of a state, as G3 is read in
`SafeAgents/Power/Axioms/CountDuration.lean`: a state has a random wait, a finite family of pairs
`(p, d)` (probability, duration), and the pairs `(q, x)` of its successors (aim probability,
count). The definitions are meanings for review (plan rule 37); every theorem is proved.

* **The two kernels.** `eventRule`: the random wait is a chance event followed by sure waits, and
  the count is the mean of D-t over the wait; its kernel is `E a^(ζD) q^ζ` and its immediate term
  `(1 − E a^(ζD))/(1 − a^ζ)` (`eventRule_eq`). `capRule`: the kernel is the power `ζ` of the
  capability `q E a^D`, and the immediate term is `(1 − (E a^D)^ζ)/(1 − a^ζ)`.
* **The axioms of G5.** `AxiomG5Sure` (compatibility): a sure wait gives G3, D-t.
  `AxiomG5Chance`: the count is the mean, over the wait, of the counts with the sure waits.
  `AxiomG5Cap`: the count depends on the wait only through the capability `E a^D`.
* **Results.** The event rule meets Sure and Chance, and they characterise it
  (`eventRule_sure`, `eventRule_chance`, `eventRule_of_axioms`). The capability rule meets Sure
  and Cap, and they characterise it for `0 < a < 1`, the immediate term included
  (`capRule_sure`, `capRule_cap`, `capRule_of_axioms`). At `ζ = 1` the two rules agree
  (`eventRule_eq_capRule_one`); for `ζ ≠ 1` they differ at the coin wait, 0 or 2 with
  probability ½ each (`eventRule_ne_capRule`, strict Jensen), so Sure, Chance and Cap together
  force `ζ = 1` (`g5_exponent_one`). The variant `capMeanRule` (kernel of the capability rule,
  immediate term of the event rule; ruling 112) meets Sure but not Cap (`not_capMeanRule_cap`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- **The mean of a function of the wait**: `Σ p f(d)` over the pairs `(p, d)` of a random wait.

* `f`: the function of the duration
* `D`: the random wait, pairs `(p, d)` of a probability and a duration

The result is a real. -/
noncomputable def waitMean (f : ℝ → ℝ) (D : Multiset (ℝ × ℝ)) : ℝ :=
  (D.map fun p => p.1 * f p.2).sum

/-- **A random wait**: pairs `(p, d)` with `p ≥ 0`, `d ≥ 0` and the probabilities summing to 1.
A sure wait `d` is the single pair `(1, d)`.

* `D`: the pairs `(p, d)`

The result is that proposition. -/
def IsWait (D : Multiset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ (D.map Prod.fst).sum = 1

/-- **The event rule of G5**: the random wait is a chance event followed by sure waits; the count
is the mean over the wait of the D-t counts, `E[c(D)] + E[a^(ζD)] Σ q^ζ x` (`eventRule_eq`).
Why this form: chance enters the count linearly, as the split of a state by nature does.

* `a`: the discount per step
* `ζ`: the exponent
* `D`: the random wait
* `m`: the pairs `(q, x)` of the successors

The result is a real. -/
noncomputable def eventRule (a ζ : ℝ) (D m : Multiset (ℝ × ℝ)) : ℝ :=
  waitMean (fun d => dtRule a ζ d m) D

/-- **The capability rule of G5**: the kernel is the power `ζ` of the capability `q E a^D` of
reaching the successor, and the immediate term is that of the sure wait with the same capability,
`(1 − (E a^D)^ζ)/(1 − a^ζ)`. Why this form: the count reads the wait only through the
capability it leaves (`AxiomG5Cap`), which fixes the immediate term (`capRule_of_axioms`).

* `a`: the discount per step
* `ζ`: the exponent
* `D`: the random wait
* `m`: the pairs `(q, x)` of the successors

The result is a real. -/
noncomputable def capRule (a ζ : ℝ) (D m : Multiset (ℝ × ℝ)) : ℝ :=
  (1 - waitMean (fun d => a ^ d) D ^ ζ) / (1 - a ^ ζ)
    + waitMean (fun d => a ^ d) D ^ ζ * (m.map fun p => p.1 ^ ζ * p.2).sum

/-- **The mixed variant** (ruling 112): the kernel of the capability rule, `(q E a^D)^ζ`, with
the immediate term of the event rule, `(1 − E a^(ζD))/(1 − a^ζ)`.

* `a`: the discount per step
* `ζ`: the exponent
* `D`: the random wait
* `m`: the pairs `(q, x)` of the successors

The result is a real. -/
noncomputable def capMeanRule (a ζ : ℝ) (D m : Multiset (ℝ × ℝ)) : ℝ :=
  (1 - waitMean (fun d => a ^ (ζ * d)) D) / (1 - a ^ ζ)
    + waitMean (fun d => a ^ d) D ^ ζ * (m.map fun p => p.1 ^ ζ * p.2).sum

/-- **The compatibility axiom of G5**: with a sure wait `d` the rule is that of G3, D-t.

* `R`: the rule, a count from the random wait and the pairs of the successors
* `a`: the discount per step
* `ζ`: the exponent

The result is that proposition. -/
def AxiomG5Sure (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ) (a ζ : ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
    R ((1, d) ::ₘ 0) m = dtRule a ζ d m

/-- **Axiom (Chance) of G5**: a random wait is a chance event followed by sure waits; the count
is the mean over the wait of the counts with the sure waits.

* `R`: the rule

The result is that proposition. -/
def AxiomG5Chance (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ D : Multiset (ℝ × ℝ), IsWait D → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
    R D m = waitMean (fun d => R ((1, d) ::ₘ 0) m) D

/-- **Axiom (Cap) of G5**: the count depends on the wait only through the capability `E a^D`:
two random waits with the same mean discount give the same count.

* `R`: the rule
* `a`: the discount per step

The result is that proposition. -/
def AxiomG5Cap (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ) (a : ℝ) : Prop :=
  ∀ D D' : Multiset (ℝ × ℝ), IsWait D → IsWait D' →
    waitMean (fun d => a ^ d) D = waitMean (fun d => a ^ d) D' →
    ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m → R D m = R D' m

/-- **The coin wait**: the wait 0 or 2, with probability ½ each.

The result is a random wait. -/
noncomputable def coinWait : Multiset (ℝ × ℝ) := (1 / 2, 0) ::ₘ (1 / 2, 2) ::ₘ 0

/-- the sure wait is a random wait, and its mean of `f` is `f d`.

* `f`: the function of the duration
* `d`: the wait (implicit)
* `hd`: `0 ≤ d`

The result is the two propositions. -/
theorem isWait_sure (f : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    IsWait ((1, d) ::ₘ 0) ∧ waitMean f ((1, d) ::ₘ 0) = f d := by
  refine ⟨⟨fun p hp => ?_, by simp⟩, by simp [waitMean]⟩
  rcases Multiset.mem_cons.1 hp with rfl | hp'
  · exact ⟨zero_le_one, hd⟩
  · simp at hp'

/-- the coin wait is a random wait, and its mean of `f` is `½ f(0) + ½ f(2)`.

* `f`: the function of the duration

The result is the two propositions. -/
theorem isWait_coin (f : ℝ → ℝ) :
    IsWait coinWait ∧ waitMean f coinWait = 1 / 2 * f 0 + 1 / 2 * f 2 := by
  refine ⟨⟨fun p hp => ?_, by simp [coinWait]; norm_num⟩, by simp [waitMean, coinWait]⟩
  simp only [coinWait, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- the mean of an affine function of `f`: `E[u + v f(D)] = u Σ p + v E f(D)`.

* `f`: the function of the duration
* `u`, `v`: the constants
* `D`: the pairs `(p, d)`

The result is the equation. -/
theorem waitMean_affine (f : ℝ → ℝ) (u v : ℝ) (D : Multiset (ℝ × ℝ)) :
    waitMean (fun d => u + v * f d) D = u * (D.map Prod.fst).sum + v * waitMean f D := by
  induction D using Multiset.induction with
  | empty => simp [waitMean]
  | cons p D ih =>
    simp only [waitMean, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih]; ring

/-- bounds of a mean over a wait: for `0 < f ≤ 1` on `[0, ∞)`, `0 < E f(D) ≤ 1`.

* `f`: the function of the duration (implicit)
* `D`: the random wait (implicit)
* `hD`: `D` is a random wait
* `h0`: `0 < f d` for `d ≥ 0`
* `h1`: `f d ≤ 1` for `d ≥ 0`

The result is `0 < waitMean f D ∧ waitMean f D ≤ 1`. -/
theorem waitMean_pos_le_one {f : ℝ → ℝ} {D : Multiset (ℝ × ℝ)} (hD : IsWait D)
    (h0 : ∀ d, 0 ≤ d → 0 < f d) (h1 : ∀ d, 0 ≤ d → f d ≤ 1) :
    0 < waitMean f D ∧ waitMean f D ≤ 1 := by
  have key : ∀ D : Multiset (ℝ × ℝ), (∀ p ∈ D, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      0 ≤ waitMean f D ∧ (0 < (D.map Prod.fst).sum → 0 < waitMean f D) ∧
        waitMean f D ≤ (D.map Prod.fst).sum := by
    intro D
    induction D using Multiset.induction with
    | empty => intro _; simp [waitMean]
    | cons p D ih =>
      intro h
      obtain ⟨i0, i1, i2⟩ := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
      obtain ⟨hp, hd⟩ := h p (Multiset.mem_cons_self p D)
      have f0 := h0 _ hd
      have f1 := h1 _ hd
      simp only [waitMean, Multiset.map_cons, Multiset.sum_cons] at i0 i1 i2 ⊢
      have t0 : 0 ≤ p.1 * f p.2 := mul_nonneg hp f0.le
      refine ⟨by linarith, fun hs => ?_, by nlinarith⟩
      rcases hp.eq_or_lt with hp0 | hp0
      · have := i1 (by linarith)
        linarith
      · have := mul_pos hp0 f0
        linarith
  obtain ⟨_, k1, k2⟩ := key D hD.1
  rw [hD.2] at k1 k2
  exact ⟨k1 one_pos, k2⟩

/-- **The event rule in closed form**: on a random wait,
`(1 − E a^(ζD))/(1 − a^ζ) + E a^(ζD) Σ q^ζ x`: the kernel is `E a^(ζD) q^ζ`.

* `a`, `ζ`: the discount and the exponent
* `D`: the random wait (implicit)
* `m`: the pairs of the successors
* `hD`: `D` is a random wait

The result is the equation. -/
theorem eventRule_eq (a ζ : ℝ) {D : Multiset (ℝ × ℝ)} (m : Multiset (ℝ × ℝ)) (hD : IsWait D) :
    eventRule a ζ D m = (1 - waitMean (fun d => a ^ (ζ * d)) D) / (1 - a ^ ζ)
      + waitMean (fun d => a ^ (ζ * d)) D * (m.map fun p => p.1 ^ ζ * p.2).sum := by
  have h : (fun d => dtRule a ζ d m) = fun d => 1 / (1 - a ^ ζ)
      + ((m.map fun p => p.1 ^ ζ * p.2).sum - 1 / (1 - a ^ ζ)) * a ^ (ζ * d) := by
    funext d
    simp only [dtRule, durRule]
    ring
  rw [eventRule, h, waitMean_affine, hD.2]
  ring

/-- **The event rule meets the compatibility axiom**.

* `a`, `ζ`: the discount and the exponent

The result is `AxiomG5Sure (eventRule a ζ) a ζ`. -/
theorem eventRule_sure (a ζ : ℝ) : AxiomG5Sure (eventRule a ζ) a ζ := by
  intro d _ m _
  simp [eventRule, waitMean]

/-- **The event rule meets (Chance)**.

* `a`, `ζ`: the discount and the exponent

The result is `AxiomG5Chance (eventRule a ζ)`. -/
theorem eventRule_chance (a ζ : ℝ) : AxiomG5Chance (eventRule a ζ) := by
  intro D _ m _
  simp [eventRule, waitMean]

/-- **Sure and (Chance) characterise the event rule**: a rule meeting both is the event rule on
every random wait.

* `R`: the rule (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `hS`: the compatibility axiom
* `hC`: (Chance)
* `D`: the wait, a law of durations

The result is that `R D m = eventRule a ζ D m` on random waits. -/
theorem eventRule_of_axioms {R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ} {a ζ : ℝ}
    (hS : AxiomG5Sure R a ζ) (hC : AxiomG5Chance R) :
    ∀ D : Multiset (ℝ × ℝ), IsWait D → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
      R D m = eventRule a ζ D m := by
  intro D hD m hm
  rw [hC D hD m hm, eventRule, waitMean, waitMean]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  rw [hS p.2 (hD.1 p hp).2 m hm]

/-- **The capability rule meets the compatibility axiom**, for `a > 0`.

* `a`, `ζ`: the discount and the exponent (implicit for `a`)
* `ha`: `0 < a`

The result is `AxiomG5Sure (capRule a ζ) a ζ`. -/
theorem capRule_sure {a : ℝ} (ha : 0 < a) (ζ : ℝ) : AxiomG5Sure (capRule a ζ) a ζ := by
  intro d _ m _
  have h : (a ^ d) ^ ζ = a ^ (ζ * d) := by rw [mul_comm, Real.rpow_mul ha.le]
  simp [capRule, waitMean, dtRule, durRule, h]

/-- **The capability rule meets (Cap)**.

* `a`, `ζ`: the discount and the exponent

The result is `AxiomG5Cap (capRule a ζ) a`. -/
theorem capRule_cap (a ζ : ℝ) : AxiomG5Cap (capRule a ζ) a := by
  intro D D' _ _ h m _
  simp only [capRule, h]

/-- **Sure and (Cap) characterise the capability rule**, the immediate term included, for
`0 < a < 1`: a rule meeting both is the capability rule on every random wait. The wait `D` has
the capability of the sure wait `d` with `a^d = E a^D`.

* `R`: the rule (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a < 1`
* `hS`: the compatibility axiom
* `hK`: (Cap)
* `D`: the wait, a law of durations

The result is that `R D m = capRule a ζ D m` on random waits. -/
theorem capRule_of_axioms {R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ} {a ζ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hS : AxiomG5Sure R a ζ) (hK : AxiomG5Cap R a) :
    ∀ D : Multiset (ℝ × ℝ), IsWait D → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
      R D m = capRule a ζ D m := by
  intro D hD m hm
  obtain ⟨hE0, hE1⟩ := waitMean_pos_le_one (f := fun d => a ^ d) hD
    (fun d _ => Real.rpow_pos_of_pos ha d) (fun d hd => Real.rpow_le_one ha.le ha1.le hd)
  have hla : Real.log a < 0 := Real.log_neg ha ha1
  set E := waitMean (fun d => a ^ d) D with hE
  have hd : 0 ≤ Real.log E / Real.log a :=
    div_nonneg_of_nonpos (Real.log_nonpos hE0.le hE1) hla.le
  have hpow : a ^ (Real.log E / Real.log a) = E := by
    rw [Real.rpow_def_of_pos ha, mul_div_cancel₀ _ hla.ne, Real.exp_log hE0]
  obtain ⟨hw, hm1⟩ := isWait_sure (fun d => a ^ d) hd
  rw [hK D _ hD hw (by rw [hm1, hpow]) m hm, hS _ hd m hm, capRule, ← hE]
  have h : a ^ (ζ * (Real.log E / Real.log a)) = E ^ ζ := by
    rw [mul_comm, Real.rpow_mul ha.le, hpow]
  simp only [dtRule, durRule, h]

/-- **At `ζ = 1` the two rules agree** on every random wait.

* `a`: the discount
* `D`: the random wait (implicit)
* `m`: the pairs of the successors
* `hD`: `D` is a random wait

The result is the equation. -/
theorem eventRule_eq_capRule_one (a : ℝ) {D : Multiset (ℝ × ℝ)} (m : Multiset (ℝ × ℝ))
    (hD : IsWait D) : eventRule a 1 D m = capRule a 1 D m := by
  rw [eventRule_eq a 1 m hD]
  simp [capRule]

/-- strict Jensen at two points: `(½ + ½ x)^ζ ≠ ½ + ½ x^ζ` for `0 < x ≠ 1` and `0 < ζ ≠ 1`.

* `x`, `ζ`: the point and the exponent (implicit)
* `hx`: `0 < x`
* `hx1`: `x ≠ 1`
* `hζ`: `0 < ζ`
* `hζ1`: `ζ ≠ 1`

The result is the inequation. -/
theorem half_rpow_ne {x ζ : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (hζ : 0 < ζ) (hζ1 : ζ ≠ 1) :
    (1 / 2 * 1 + 1 / 2 * x) ^ ζ ≠ 1 / 2 * 1 + 1 / 2 * x ^ ζ := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  rcases lt_or_gt_of_ne hζ1 with h | h
  · have := (Real.strictConcaveOn_rpow hζ h).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hx.le)
      (Ne.symm hx1) h2 h2 (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at this
    exact ne_of_gt this
  · have := (strictConvexOn_rpow h).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hx.le)
      (Ne.symm hx1) h2 h2 (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at this
    exact ne_of_lt this

/-- the immediate terms at the coin wait differ: `E a^(ζD) ≠ (E a^D)^ζ` there, for
`0 < a ≠ 1` and `0 < ζ ≠ 1`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`
* `hζ1`: `ζ ≠ 1`

The result is the inequation. -/
theorem coinWait_kernel_ne {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) (hζ1 : ζ ≠ 1) :
    waitMean (fun d => a ^ d) coinWait ^ ζ ≠ waitMean (fun d => a ^ (ζ * d)) coinWait := by
  rw [(isWait_coin _).2, (isWait_coin _).2]
  have hx : (0 : ℝ) < a ^ (2 : ℝ) := Real.rpow_pos_of_pos ha 2
  have hx1 : a ^ (2 : ℝ) ≠ 1 := rpow_ne_one_of ha ha1 two_ne_zero
  have := half_rpow_ne hx hx1 hζ hζ1
  rw [← Real.rpow_mul ha.le, mul_comm (2 : ℝ) ζ] at this
  simpa only [mul_zero, Real.rpow_zero] using this

/-- **For `ζ ≠ 1` the two rules differ**: at the coin wait with no successor, for `0 < a ≠ 1`
and `0 < ζ ≠ 1` (strict Jensen; the kernels `E a^(ζD)` and `(E a^D)^ζ` differ there).

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`
* `hζ1`: `ζ ≠ 1`

The result is `eventRule a ζ coinWait 0 ≠ capRule a ζ coinWait 0`. -/
theorem eventRule_ne_capRule {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) (hζ1 : ζ ≠ 1) :
    eventRule a ζ coinWait 0 ≠ capRule a ζ coinWait 0 := by
  have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (rpow_ne_one_of ha ha1 hζ.ne'))
  rw [eventRule_eq a ζ 0 (isWait_coin id).1]
  simp only [capRule, Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero]
  intro h
  rw [div_left_inj₀ h1] at h
  exact coinWait_kernel_ne ha ha1 hζ hζ1 (by linarith)

/-- **Sure, (Chance) and (Cap) together force `ζ = 1`**, for `0 < a < 1` and `ζ > 0`: the two
readings of a random wait are incompatible at every other exponent.

* `R`: the rule (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a < 1`
* `hζ`: `0 < ζ`
* `hS`: the compatibility axiom
* `hC`: (Chance)
* `hK`: (Cap)

The result is `ζ = 1`. -/
theorem g5_exponent_one {R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ} {a ζ : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (hζ : 0 < ζ) (hS : AxiomG5Sure R a ζ) (hC : AxiomG5Chance R)
    (hK : AxiomG5Cap R a) : ζ = 1 := by
  by_contra hζ1
  have h0 : PairsIn (Ici 0) 0 := (pairsIn_zero_one (zero_le_one' ℝ)).1
  have hw := (isWait_coin id).1
  exact eventRule_ne_capRule ha ha1.ne hζ hζ1
    ((eventRule_of_axioms hS hC _ hw 0 h0).symm.trans (capRule_of_axioms ha ha1 hS hK _ hw 0 h0))

/-- **The mixed variant meets the compatibility axiom**, for `a > 0`.

* `a`, `ζ`: the discount and the exponent (implicit for `a`)
* `ha`: `0 < a`

The result is `AxiomG5Sure (capMeanRule a ζ) a ζ`. -/
theorem capMeanRule_sure {a : ℝ} (ha : 0 < a) (ζ : ℝ) : AxiomG5Sure (capMeanRule a ζ) a ζ := by
  intro d _ m _
  have h : (a ^ d) ^ ζ = a ^ (ζ * d) := by rw [mul_comm, Real.rpow_mul ha.le]
  simp [capMeanRule, waitMean, dtRule, durRule, h]

/-- **The mixed variant does not meet (Cap)**, for `0 < a < 1` and `0 < ζ ≠ 1`: with no
successor it is the event rule, which differs from the capability rule at the coin wait.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a < 1`
* `hζ`: `0 < ζ`
* `hζ1`: `ζ ≠ 1`

The result is `¬ AxiomG5Cap (capMeanRule a ζ) a`. -/
theorem not_capMeanRule_cap {a ζ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hζ : 0 < ζ) (hζ1 : ζ ≠ 1) :
    ¬ AxiomG5Cap (capMeanRule a ζ) a := by
  intro hK
  have h0 : PairsIn (Ici 0) 0 := (pairsIn_zero_one (zero_le_one' ℝ)).1
  have hw := (isWait_coin id).1
  have h := capRule_of_axioms ha ha1 (capMeanRule_sure ha ζ) hK _ hw 0 h0
  refine eventRule_ne_capRule ha ha1.ne hζ hζ1 ?_
  rw [← h, eventRule_eq a ζ 0 hw]
  simp [capMeanRule]

end SafeAgents

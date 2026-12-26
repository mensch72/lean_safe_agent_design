import Mathlib.Topology.Sion
import SafeAgents.CIRL.BeliefAlg
import SafeAgents.Rules.ProposalBrouwer
import SafeAgents.Rules.ProposalHarm
import SafeAgents.Steer.SequentialAux

/-!
# A small game in which one side draws lots that the other side does not see

Two sides choose at the same time, each from a finite list. The number `g a b` is a loss of the
first side, if it takes `a` and the other side takes `b`. The first side may draw lots: a law on its
list. The other side knows the law, but not what has been drawn.

* **`lotsWorst`**: the greatest mean loss that the other side can bring about against a law.
* **`lotsValue`**: the least such number over all laws. It is what the first side can promise.
* **`exists_saddle`**: some law of the first side keeps the mean loss at the value or below against
  every choice of the other side; and some law of the other side keeps it at the value or above
  against every choice of the first side. This is von Neumann's minimax theorem. It is read off
  Sion's theorem in Mathlib (`Sion.exists_isSaddlePointOn`).
* **`lotsValue_unique`**: a number with two such laws is the value.
* **`lotsValue_le_seen`**: the value is at most what the first side can promise without lots, or if
  the other side sees what has been drawn.

`Trial/Rules/VersionsHidden.lean` uses this at every state of a model.

Definitions: `lotsWorst`, `lotsValue`, `pointLaw`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax exists_lmin_eq le_lmax lmax_le exists_lmax_eq lmax_congr)

variable {A B : Type}

/-! ### Laws on a list -/

/-- A law on a list is a probability.

* `A`: the points of the list (implicit)
* `l`: the list (implicit)
* `p`, `hp`: the law (implicit), as a function that gives each point its weight

The result is that the weighted list of `p` on `l` has weights at least 0 with the sum 1. -/
theorem lawsOn_isProb {l : List A} {p : A → ℝ} (hp : p ∈ lawsOn l) : (FinDist.ofFn l p).IsProb := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact hp.1 a
  · show (((l.map fun a => (a, p a)).map Prod.snd).sum : ℝ) = 1
    rw [List.map_map]
    exact hp.2.2

/-- What the weighted list of a function charges has a weight that is not 0, and it is in the list.

* `A`: the points of the list (implicit)
* `l`, `p`: the list and the function (implicit)
* `a`, `h`: a point that is charged

The result is a conjunction. -/
theorem of_charges_ofFn {l : List A} {p : A → ℝ} {a : A} (h : (FinDist.ofFn l p).Charges a) :
    a ∈ l ∧ p a ≠ 0 := by
  obtain ⟨w, hw, h0⟩ := h
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨hb, h0⟩

open Classical in
/-- **The law that takes one point of a list for sure.** A list may name a point several times; then
the weight 1 is shared out.

* `A`: the points of the list (implicit)
* `l`, `a`: the list and the point

The result is a function that gives each point its weight. -/
noncomputable def pointLaw (l : List A) (a : A) : A → ℝ :=
  fun c => if c = a then 1 / (l.count a : ℝ) else 0

open Classical in
/-- The sum over a list of a number that is `x` at one point and 0 elsewhere.

* `A`: the points of the list (implicit)
* `a`, `x`: the point and the number
* `l`: the list

The result is an equation. -/
theorem sum_at_point (a : A) (x : ℝ) (l : List A) :
    (l.map fun c => if c = a then x else 0).sum = (l.count a : ℝ) * x := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : c = a
    · subst h
      simp only [ite_true, beq_self_eq_true, Nat.cast_add, Nat.cast_one]
      ring
    · simp [h]

/-- The law of one point is a law on the list.

* `A`: the points of the list (implicit)
* `l`, `a`, `ha`: the list and a point of it (the first two implicit)

The result is membership in `lawsOn l`. -/
theorem pointLaw_mem {l : List A} {a : A} (ha : a ∈ l) : pointLaw l a ∈ lawsOn l := by
  classical
  refine ⟨fun c => ?_, fun c hc => ?_, ?_⟩
  · unfold pointLaw
    split
    · positivity
    · exact le_rfl
  · unfold pointLaw
    rw [ite_eq_right]
    rintro rfl
    exact hc ha
  · have h0 : (l.count a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.count_pos_iff.2 ha).ne'
    have h1 := sum_at_point a (1 / (l.count a : ℝ)) l
    rw [mul_one_div_cancel h0] at h1
    refine (congrArg List.sum (List.map_congr_left fun c _ => ?_)).trans h1
    unfold pointLaw
    split_ifs <;> rfl

/-- The mean under the law of one point is the value there.

* `A`: the points of the list (implicit)
* `l`, `a`, `ha`: the list and a point of it (the first two implicit)
* `h`: the function

The result is an equation. -/
theorem expect_pointLaw {l : List A} {a : A} (ha : a ∈ l) (h : A → ℝ) :
    (FinDist.ofFn l (pointLaw l a)).expect h = h a := by
  have hp := lawsOn_isProb (pointLaw_mem ha)
  have e : ∀ c, (FinDist.ofFn l (pointLaw l a)).Charges c → h c = h a := fun c hc => by
    by_contra hne
    refine (of_charges_ofFn hc).2 ?_
    unfold pointLaw
    exact ite_eq_right fun hca => hne (by rw [hca])
  exact le_antisymm (expect_le_of_charged hp fun c hc => (e c hc).le)
    (le_expect_of_charged hp fun c hc => (e c hc).ge)

/-- The mean is linear in the law: the case of a mixture.

* `A`: the points of the list (implicit)
* `l`, `h`: the list and the function
* `p`, `q`, `x`, `y`: two laws and their shares

The result is an equation. -/
theorem expect_mix (l : List A) (h : A → ℝ) (p q : A → ℝ) (x y : ℝ) :
    (FinDist.ofFn l (x • p + y • q)).expect h =
      x * (FinDist.ofFn l p).expect h + y * (FinDist.ofFn l q).expect h := by
  rw [Steerability.expect_ofFn, Steerability.expect_ofFn, Steerability.expect_ofFn,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  show (x * p a + y * q a) * h a = x * (p a * h a) + y * (q a * h a)
  ring

/-- The mean depends continuously on the law.

* `A`: the points of the list (implicit)
* `l`, `h`: the list and the function

The result is continuity in the weights. -/
theorem continuous_expect_ofFn (l : List A) (h : A → ℝ) :
    Continuous fun p : A → ℝ => (FinDist.ofFn l p).expect h := by
  simp only [Steerability.expect_ofFn]
  exact continuous_list_sum l fun a _ => (continuous_apply a).mul continuous_const

/-! ### The value -/

/-- **The greatest mean loss against a law**: the other side knows the law and not what has been
drawn.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `m`: the lists of the two sides
* `g`: the loss
* `p`: the law of the first side

The result is a real number. -/
noncomputable def lotsWorst (l : List A) (m : List B) (g : A → B → ℝ) (p : A → ℝ) : ℝ :=
  lmax (fun b => (FinDist.ofFn l p).expect fun a => g a b) m

/-- **What the first side can promise if it may draw lots that the other side does not see**: the
least of the greatest mean losses, over all laws on its list.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `m`: the lists of the two sides
* `g`: the loss

The result is a real number. -/
noncomputable def lotsValue (l : List A) (m : List B) (g : A → B → ℝ) : ℝ :=
  sInf (lotsWorst l m g '' lawsOn l)

variable {l : List A} {m : List B} {g : A → B → ℝ}

/-- A lot of the other side that brings about at least `v` against every choice brings it about
against every law, and so some single choice does.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `m`, `g`: the lists and the loss (implicit)
* `q`, `hq`: a law of the other side (`q` implicit)
* `v`, `h`: its mean is at least `v` against every choice of the first side (`v` implicit)
* `p`, `hp`: a law of the first side (`p` implicit)

The result is an inequality. -/
theorem le_lotsWorst {q : B → ℝ} (hq : q ∈ lawsOn m) {v : ℝ}
    (h : ∀ a ∈ l, v ≤ (FinDist.ofFn m q).expect (g a)) {p : A → ℝ} (hp : p ∈ lawsOn l) :
    v ≤ lotsWorst l m g p := by
  have h1 : v ≤ (FinDist.ofFn l p).expect fun a => (FinDist.ofFn m q).expect (g a) :=
    le_expect_of_charged (lawsOn_isProb hp) fun a ha => h a (of_charges_ofFn ha).1
  rw [CIRL.expect_comm] at h1
  exact h1.trans (expect_le_of_charged (lawsOn_isProb hq) fun b hb =>
    le_lmax (fun b => (FinDist.ofFn l p).expect fun a => g a b) (of_charges_ofFn hb).1)

/-- **A number with two such laws is the value.**

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `m`, `g`: the lists and the loss (implicit)
* `hm`: the other side can do something
* `p`, `hp`, `q`, `hq`: a law of each side (`p`, `q` implicit)
* `v`: the number (implicit)
* `h1`: against `p` no choice of the other side brings about more than `v`
* `h2`: against `q` no choice of the first side brings about less than `v`

The result is an equation. -/
theorem lotsValue_unique (hm : m ≠ []) {p : A → ℝ} (hp : p ∈ lawsOn l) {q : B → ℝ}
    (hq : q ∈ lawsOn m) {v : ℝ} (h1 : ∀ b ∈ m, ((FinDist.ofFn l p).expect fun a => g a b) ≤ v)
    (h2 : ∀ a ∈ l, v ≤ (FinDist.ofFn m q).expect (g a)) : lotsValue l m g = v := by
  refine IsLeast.csInf_eq ⟨⟨p, hp, le_antisymm (lmax_le _ hm h1) (le_lotsWorst hq h2 hp)⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  exact le_lotsWorst hq h2 hp'

/-- **The minimax theorem for two lists**: some law of the first side keeps the mean loss at the
value or below against every choice of the other side, and some law of the other side keeps it at
the value or above against every choice of the first side.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `hl`, `m`, `hm`: the lists of the two sides, not empty (`l`, `m` implicit)
* `g`: the loss

The result: the two laws, each with its property. -/
theorem exists_saddle (hl : l ≠ []) (hm : m ≠ []) (g : A → B → ℝ) :
    ∃ p ∈ lawsOn l, ∃ q ∈ lawsOn m,
      (∀ b ∈ m, ((FinDist.ofFn l p).expect fun a => g a b) ≤ lotsValue l m g) ∧
        ∀ a ∈ l, lotsValue l m g ≤ (FinDist.ofFn m q).expect (g a) := by
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil m hm
  let f : (A → ℝ) → (B → ℝ) → ℝ := fun p q =>
    (FinDist.ofFn l p).expect fun a => (FinDist.ofFn m q).expect (g a)
  have swap : ∀ p q, f p q = (FinDist.ofFn m q).expect fun b =>
      (FinDist.ofFn l p).expect fun a => g a b := fun p q => CIRL.expect_comm _ _ _
  have c1 : ∀ q, Continuous fun p => f p q := fun q => continuous_expect_ofFn l _
  have c2 : ∀ p, Continuous fun q => f p q := fun p => by
    simp only [swap]
    exact continuous_expect_ofFn m _
  have x1 : ∀ q, QuasiconvexOn ℝ (lawsOn l) fun p => f p q := fun q =>
    ConvexOn.quasiconvexOn ⟨convex_lawsOn l, fun p _ p' _ x y _ _ _ =>
      (expect_mix l (fun a => (FinDist.ofFn m q).expect (g a)) p p' x y).le⟩
  have x2 : ∀ p, QuasiconcaveOn ℝ (lawsOn m) fun q => f p q := fun p => by
    simp only [swap]
    exact ConcaveOn.quasiconcaveOn ⟨convex_lawsOn m, fun q _ q' _ x y _ _ _ =>
      (expect_mix m (fun b => (FinDist.ofFn l p).expect fun a => g a b) q q' x y).ge⟩
  obtain ⟨p, hp, q, hq, h⟩ := Sion.exists_isSaddlePointOn (f := f)
    ⟨_, pointLaw_mem ha₀⟩ (convex_lawsOn l) (isCompact_lawsOn l)
    (fun q _ => (c1 q).lowerSemicontinuous.lowerSemicontinuousOn _) (fun q _ => x1 q)
    (convex_lawsOn m) ⟨_, pointLaw_mem hb₀⟩ (isCompact_lawsOn m)
    (fun p _ => (c2 p).upperSemicontinuous.upperSemicontinuousOn _) (fun p _ => x2 p)
  have h1 : ∀ b ∈ m, ((FinDist.ofFn l p).expect fun a => g a b) ≤ f p q := fun b hb => by
    have := h p hp (pointLaw m b) (pointLaw_mem hb)
    rwa [swap p, expect_pointLaw hb] at this
  have h2 : ∀ a ∈ l, f p q ≤ (FinDist.ofFn m q).expect (g a) := fun a ha => by
    have := h (pointLaw l a) (pointLaw_mem ha) q hq
    rwa [show f (pointLaw l a) q = _ from expect_pointLaw ha _] at this
  rw [lotsValue_unique hm hp hq h1 h2]
  exact ⟨p, hp, q, hq, h1, h2⟩

/-- The value reads the loss on the two lists only.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `hl`, `m`, `hm`: the lists of the two sides, not empty (`l`, `m` implicit)
* `g`, `g'`, `h`: two losses that agree there (the first two implicit)

The result is an equation. -/
theorem lotsValue_congr (hl : l ≠ []) (hm : m ≠ []) {g g' : A → B → ℝ}
    (h : ∀ a ∈ l, ∀ b ∈ m, g a b = g' a b) : lotsValue l m g = lotsValue l m g' := by
  obtain ⟨p, hp, q, hq, h1, h2⟩ := exists_saddle hl hm g'
  refine lotsValue_unique hm hp hq (fun b hb => le_of_eq_of_le ?_ (h1 b hb))
    fun a ha => (h2 a ha).trans_eq ?_
  · exact FinDist.expect_congr _ _ _ fun a ha h0 =>
      h a.1 (of_charges_ofFn ⟨a.2, ha, h0⟩).1 b hb
  · exact FinDist.expect_congr _ _ _ fun b hb h0 =>
      (h a ha b.1 (of_charges_ofFn ⟨b.2, hb, h0⟩).1).symm

/-- **Hidden lots promise at least as much**: the value is at most what the first side can promise
without lots.

* `A`, `B`: what the two sides choose from (implicit)
* `l`, `hl`, `m`, `hm`: the lists of the two sides, not empty (`l`, `m` implicit)
* `g`: the loss

The result is an inequality; its right side is the least of the greatest losses. -/
theorem lotsValue_le_seen (hl : l ≠ []) (hm : m ≠ []) (g : A → B → ℝ) :
    lotsValue l m g ≤ lmin (fun a => lmax (g a) m) l := by
  obtain ⟨p, hp, q, hq, _, h2⟩ := exists_saddle hl hm g
  obtain ⟨a, ha, e⟩ := exists_lmin_eq (fun a => lmax (g a) m) hl
  rw [e]
  exact (h2 a ha).trans (expect_le_of_charged (lawsOn_isProb hq) fun b hb =>
    le_lmax (g a) (of_charges_ofFn hb).1)

end SafeAgents.Constrained

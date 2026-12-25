import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import SafeAgents.Axiomatics.ClassicalProofsSeqCount

/-!
# Steps in different coordinates (second tool of the proof of Q1 for sequences)

`SepData S Φ` bundles the hypotheses of `QuasiArithRepSeq` for a finite index type in which any
two coordinates leave a third. A step is a coordinate with two points of `S`. `StepLe i a b j c d`
says that the step `a → b` in the coordinate `i` is at most the step `c → d` in `j`: to go up from
`a` to `b` in `i` and down from `d` to `c` in `j` does not raise `Φ`, whatever the other
coordinates are.

* `stepLe_of_one`: one setting of the other coordinates decides (independence);
* `stepLe_trans`: the relation is transitive over three coordinates;
* `exists_exact`, `exists_small`, `exists_chain`: exact, small and finitely many steps, by the
  intermediate value theorem and compactness;
* `IsRuler`, `SmallR`, `BigR`: matched steps `s → r i` in all coordinates as the unit of length,
  and the relations "at most" and "at least one unit", which form a `StepPair` (`stepPair`);
* `lt_of_counts`: **the comparison**: if the coordinates that go up need fewer units than fit in
  those that go down, then `Φ` falls.

**Status**: proved in Lean, with the standard axioms only.  The definitions are devices of the
proof.
-/

namespace SafeAgents
open Set Function

/-- **The hypotheses of Q1 for sequences, bundled** (a device of the proof), for a finite index
type in which any two coordinates leave a third.

* `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable equality
* `ι`: the coordinates
* `S`: the set of the entries
* `Φ`: the function on the points `ι → ℝ`

The result is the proposition that all five fields hold. -/
structure SepData {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set ℝ) (Φ : (ι → ℝ) → ℝ) :
    Prop where
  /-- `S` is an interval. -/
  ord : S.OrdConnected
  /-- `Φ` is continuous on the points with entries in `S`. -/
  cont : ContinuousOn Φ {x | ∀ i, x i ∈ S}
  /-- `Φ` is strictly increasing in each entry. -/
  mono : ∀ (i : ι) (x : ι → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S → a < b →
    Φ (update x i a) < Φ (update x i b)
  /-- `Φ` orders two points with a common entry independently of that entry. -/
  indep : ∀ (i : ι) (x y : ι → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → (∀ j, y j ∈ S) → a ∈ S → b ∈ S →
    (Φ (update x i a) < Φ (update y i a) ↔ Φ (update x i b) < Φ (update y i b))
  /-- For any two coordinates there is a third. -/
  third : ∀ i j : ι, ∃ l, l ≠ i ∧ l ≠ j

/-- **The step `a → b` in the coordinate `i` is at most the step `c → d` in `j`** (a device of the
proof): going up from `a` to `b` in `i` and down from `d` to `c` in `j` does not raise `Φ`.

* `[DecidableEq ι]`: the type of the coordinates, with decidable equality
* `ι`: the coordinates
* `S`, `Φ`: the set of the entries and the function
* `i`, `a`, `b`: the first step
* `j`, `c`, `d`: the second step

The result is that proposition, for all values in `S` of the other coordinates. -/
def StepLe {ι : Type} [DecidableEq ι] (S : Set ℝ) (Φ : (ι → ℝ) → ℝ) (i : ι) (a b : ℝ) (j : ι)
    (c d : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ k, z k ∈ S) → Φ (update (update z i b) j c) ≤ Φ (update (update z i a) j d)

/-- **A unit of length in every coordinate** (a device of the proof): matched steps `s → r i`.

* `[DecidableEq ι]`: the type of the coordinates, with decidable equality
* `ι`: the coordinates
* `S`, `Φ`: the set of the entries and the function
* `s`: the common start
* `r`: the ends, one per coordinate

The result is the proposition that all three fields hold. -/
structure IsRuler {ι : Type} [DecidableEq ι] (S : Set ℝ) (Φ : (ι → ℝ) → ℝ) (s : ℝ) (r : ι → ℝ) :
    Prop where
  /-- The ends are in `S`. -/
  mem : ∀ i, r i ∈ S
  /-- The ends are above the start. -/
  lt : ∀ i, s < r i
  /-- The units of two coordinates match. -/
  eq : ∀ i j, i ≠ j → StepLe S Φ i s (r i) j s (r j)

/-- `b` is at most one unit above `a` in the coordinate `i`.

* `[DecidableEq ι]`: the type of the coordinates, with decidable equality
* `ι`, `S`, `Φ`, `s`, `r`: as in `IsRuler`
* `i`, `a`, `b`: the coordinate and the two points

The result is that proposition, measured in every other coordinate. -/
def SmallR {ι : Type} [DecidableEq ι] (S : Set ℝ) (Φ : (ι → ℝ) → ℝ) (s : ℝ) (r : ι → ℝ) (i : ι)
    (a b : ℝ) : Prop := ∀ l, l ≠ i → StepLe S Φ i a b l s (r l)

/-- `b` is at least one unit above `a` in the coordinate `i`.

* `[DecidableEq ι]`: the type of the coordinates, with decidable equality
* `ι`, `S`, `Φ`, `s`, `r`: as in `IsRuler`
* `i`, `a`, `b`: the coordinate and the two points

The result is that proposition, measured in every other coordinate. -/
def BigR {ι : Type} [DecidableEq ι] (S : Set ℝ) (Φ : (ι → ℝ) → ℝ) (s : ℝ) (r : ι → ℝ) (i : ι)
    (a b : ℝ) : Prop := ∀ l, l ≠ i → StepLe S Φ l s (r l) i a b

namespace SepData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ℝ} {Φ : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- a point with entries in `S` keeps them when one entry is replaced.

* `ι`, `[DecidableEq ι]`: the type of the coordinates, with decidable equality
* `S`: the set of the entries
* `k`: a coordinate
* `x`: a point, given by its entries
* `a`: a point of `S`
* `hx`, `ha`: the entries of `x` and the new entry `a` are in `S`
* `i`: the coordinate

The result: the entries of the new point are in `S`. -/
theorem upd {x : ι → ℝ} (hx : ∀ k, x k ∈ S) {a : ℝ} (ha : a ∈ S) (i : ι) (k : ι) :
    update x i a k ∈ S := by
  rcases eq_or_ne k i with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]; exact hx k

/-- `Φ` is monotone in two entries.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `z`: a point, given by its entries
* `b`, `b'`, `c`, `c'`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates `i` and `j` differ
* `hz`, `hb`, `hb'`, `hc`, `hc'`: all entries are in `S`
* `hbb`, `hcc`: `b ≤ b'` and `c ≤ c'`

The result is the inequality of the two values of `Φ`. -/
theorem mono_two (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {z : ι → ℝ} (hz : ∀ k, z k ∈ S)
    {b b' c c' : ℝ} (hb : b ∈ S) (hb' : b' ∈ S) (hc : c ∈ S) (hc' : c' ∈ S) (hbb : b ≤ b')
    (hcc : c ≤ c') : Φ (update (update z i b) j c) ≤ Φ (update (update z i b') j c') := by
  have h1 : Φ (update (update z i b) j c) ≤ Φ (update (update z i b') j c) := by
    rw [update_comm hij, update_comm hij]
    rcases hbb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (H.mono i _ b b' (upd hz hc j) hb hb' h).le
  refine h1.trans ?_
  rcases hcc.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (H.mono j _ c c' (upd hz hb' i) hc hc' h).le

/-- `Φ` is monotone in all entries together.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `x`, `y`: points, given by their entries
* `H`: the hypotheses of Q1
* `hx`, `hy`: the entries of `x` and `y` are in `S`
* `h`: `x ≤ y` entry by entry

The result: `Φ x ≤ Φ y`. -/
theorem mono_all (H : SepData S Φ) {x y : ι → ℝ} (hx : ∀ k, x k ∈ S) (hy : ∀ k, y k ∈ S)
    (h : ∀ k, x k ≤ y k) : Φ x ≤ Φ y := by
  have key : ∀ A : Finset ι, Φ x ≤ Φ (A.piecewise y x) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert l A hl ih =>
      rw [Finset.piecewise_insert]
      set w := A.piecewise y x with hw
      have hwS : ∀ k, w k ∈ S := fun k => by
        by_cases hk : k ∈ A <;> simp [hw, hk, hx k, hy k]
      have hwl : w l = x l := by simp [hw, hl]
      refine ih.trans ?_
      conv_lhs => rw [← update_eq_self l w]
      rcases (h l).eq_or_lt with e | e
      · rw [hwl, e]
      · rw [hwl]; exact (H.mono l w _ _ hwS (hx l) (hy l) e).le
  simpa using key Finset.univ

/-- `Φ` is strictly monotone when one entry rises and none falls.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `j`: a coordinate
* `x`, `y`: points, given by their entries
* `H`: the hypotheses of Q1
* `hx`, `hy`: the entries of `x` and `y` are in `S`
* `h`: `x ≤ y` entry by entry
* `hj`: `x j < y j`

The result: `Φ x < Φ y`. -/
theorem lt_all (H : SepData S Φ) {x y : ι → ℝ} (hx : ∀ k, x k ∈ S) (hy : ∀ k, y k ∈ S)
    (h : ∀ k, x k ≤ y k) {j : ι} (hj : x j < y j) : Φ x < Φ y := by
  have h1 : Φ x ≤ Φ (update y j (x j)) := H.mono_all hx (upd hy (hx j) j) fun k => by
    rcases eq_or_ne k j with rfl | hk
    · rw [update_self]
    · rw [update_of_ne hk]; exact h k
  have h2 := H.mono j y _ _ hy (hx j) (hy j) hj
  rw [update_eq_self] at h2
  exact h1.trans_lt h2

/-- **One setting of the other coordinates decides** whether a step is at most another one.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `z`: a point, given by its entries
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`, `hz`: all entries are in `S`
* `h`: the inequality for the setting `z` of the other coordinates

The result: `StepLe S Φ i a b j c d`. -/
theorem stepLe_of_one (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) {z : ι → ℝ} (hz : ∀ k, z k ∈ S)
    (h : Φ (update (update z i b) j c) ≤ Φ (update (update z i a) j d)) :
    StepLe S Φ i a b j c d := by
  intro z' hz'
  have key : ∀ A : Finset ι, Φ (update (update (A.piecewise z' z) i b) j c)
      ≤ Φ (update (update (A.piecewise z' z) i a) j d) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using h
    | insert l A hl ih =>
      rw [Finset.piecewise_insert]
      set w := A.piecewise z' z with hw
      have hwS : ∀ k, w k ∈ S := fun k => by
        by_cases hk : k ∈ A <;> simp [hw, hk, hz k, hz' k]
      rcases eq_or_ne l i with rfl | hli
      · rwa [update_idem, update_idem]
      rcases eq_or_ne l j with rfl | hlj
      · have e : ∀ p q, update (update (update w l (z' l)) i p) l q = update (update w i p) l q :=
          fun p q => by rw [update_comm hli, update_idem]
        rwa [e, e]
      · have e : ∀ p q, update (update (update w l (z' l)) i p) j q
            = update (update (update w i p) j q) l (z' l) :=
          fun p q => by rw [update_comm hli, update_comm hlj]
        have e' : ∀ p q, update (update w i p) j q
            = update (update (update w i p) j q) l (w l) := fun p q => by
          have : update (update w i p) j q l = w l := by rw [update_of_ne hlj, update_of_ne hli]
          conv_rhs => rw [← this, update_eq_self]
        rw [e' b c, e' a d] at ih
        rw [e, e]
        by_contra hlt
        exact ih.not_gt ((H.indep l _ _ _ _ (upd (upd hwS ha i) hd j) (upd (upd hwS hb i) hc j)
          (hz' l) (hwS l)).1 (not_le.1 hlt))
  simpa using key Finset.univ

/-- Of two steps in different coordinates one is at most the other.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`

The result is the disjunction of the two cases. -/
theorem stepLe_total (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : StepLe S Φ i a b j c d ∨ StepLe S Φ j c d i a b := by
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  rcases le_total (Φ (update (update (fun _ => a) i b) j c))
    (Φ (update (update (fun _ => a) i a) j d)) with h | h
  · exact Or.inl (H.stepLe_of_one hij ha hb hc hd hz h)
  · refine Or.inr (H.stepLe_of_one hij.symm hc hd ha hb hz ?_)
    rwa [update_comm hij.symm, update_comm hij.symm]

/-- **Transitivity over three coordinates.**

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`, `l`: coordinates
* `a`, `b`, `c`, `d`, `e`, `f`: points of `S`
* `H`: the hypotheses of Q1
* `hij`, `hjl`, `hil`: the coordinates `i`, `j`, `l` differ
* `ha`, `hb`, `hc`, `he`, `hf`: the points are in `S`
* `h1`, `h2`: the first step is at most the second, the second at most the third

The result: the first step is at most the third. -/
theorem stepLe_trans (H : SepData S Φ) {i j l : ι} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {a b c d e f : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (h1 : StepLe S Φ i a b j c d) (h2 : StepLe S Φ j c d l e f) : StepLe S Φ i a b l e f := by
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  refine H.stepLe_of_one hil ha hb he hf (upd hz hc j) ?_
  have h1' := h1 _ (upd hz he l)
  have h2' := h2 _ (upd hz ha i)
  have e1 : ∀ p q, update (update (update (fun _ : ι => a) l e) i p) j q
      = update (update (update (fun _ : ι => a) j q) i p) l e := fun p q => by
    rw [update_comm hil.symm, update_comm hjl.symm, update_comm hij]
  have e2 : update (update (update (fun _ : ι => a) i a) j d) l e
      = update (update (update (fun _ : ι => a) j d) i a) l e := by rw [update_comm hij]
  have e3 : update (update (update (fun _ : ι => a) i a) j c) l f
      = update (update (update (fun _ : ι => a) j c) i a) l f := by rw [update_comm hij]
  rw [e1, e1] at h1'
  rw [e2, e3] at h2'
  exact h1'.trans h2'

/-- a smaller first step or a larger second step keeps the relation.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `a`, `a'`, `b`, `b'`, `c`, `c'`, `d`, `d'`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates differ
* `ha`, `ha'`, `hb`, `hb'`, `hc`, `hc'`, `hd`, `hd'`: the points are in `S`
* `haa`, `hbb`, `hcc`, `hdd`: `a ≤ a'`, `b' ≤ b`, `c' ≤ c` and `d ≤ d'`
* `h`: the step `a → b` is at most the step `c → d`

The result: the step `a' → b'` is at most the step `c' → d'`. -/
theorem stepLe_mono (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {a a' b b' c c' d d' : ℝ}
    (ha : a ∈ S) (ha' : a' ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) (hc : c ∈ S) (hc' : c' ∈ S)
    (hd : d ∈ S) (hd' : d' ∈ S) (haa : a ≤ a') (hbb : b' ≤ b) (hcc : c' ≤ c) (hdd : d ≤ d')
    (h : StepLe S Φ i a b j c d) : StepLe S Φ i a' b' j c' d' := fun z hz =>
  ((H.mono_two hij hz hb' hb hc' hc hbb hcc).trans (h z hz)).trans
    (H.mono_two hij hz ha ha' hd hd' haa hdd)

/-- a step that is at least a step up goes up.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`
* `hab`: `a < b`
* `h`: the step `a → b` in `i` is at most the step `c → d` in `j`

The result: `c < d`. -/
theorem lt_of_stepLe (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a < b) (h : StepLe S Φ i a b j c d) :
    c < d := by
  by_contra hdc
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  have h1 := h _ hz
  have h2 := H.mono_two hij hz ha ha hd hc le_rfl (not_lt.1 hdc)
  have h3 := H.mono i _ a b (upd hz hc j) ha hb hab
  rw [update_comm hij.symm, update_comm hij.symm] at h3
  exact absurd (h1.trans h2) (not_le.2 h3)

/-- the continuity of `Φ` in one entry, the entry of another coordinate fixed.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `z`: a point, given by its entries
* `c`: a point of `S`
* `H`: the hypotheses of Q1
* `i`, `l`: the coordinate that moves and the one that is fixed
* `hz`, `hc`: the entries of `z` and the entry `c` of `l` are in `S`

The result is the continuity on `S` of `t ↦ Φ (z with t at i and c at l)`. -/
theorem cont_line (H : SepData S Φ) (i l : ι) {z : ι → ℝ} (hz : ∀ k, z k ∈ S) {c : ℝ}
    (hc : c ∈ S) : ContinuousOn (fun t : ℝ => Φ (update (update z i t) l c)) S := by
  have h : Continuous fun t : ℝ => update (update z i t) l c := continuous_pi fun k => by
    simp only [update_apply]
    split_ifs <;> fun_prop
  exact H.cont.comp h.continuousOn fun _ ht => upd (upd hz ht i) hc l

/-- **An exact copy** of a step in another coordinate, where there is room for it.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `l`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hil`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`
* `hab`, `hcd`: `a ≤ b` and `c ≤ d`
* `h`: the step `c → d` in `l` is at most the step `a → b` in `i`

The result is a point `e` of `S` in `[a, b]` such that the steps `a → e` in `i` and `c → d` in `l`
match. -/
theorem exists_exact (H : SepData S Φ) {i l : ι} (hil : i ≠ l) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≤ b) (hcd : c ≤ d)
    (h : StepLe S Φ l c d i a b) :
    ∃ e ∈ S, a ≤ e ∧ e ≤ b ∧ StepLe S Φ i a e l c d ∧ StepLe S Φ l c d i a e := by
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  have h2 := h _ hz
  rw [update_comm hil.symm, update_comm hil.symm] at h2
  obtain ⟨e, he, hge⟩ := intermediate_value_Icc hab
    ((H.cont_line i l hz hc).mono (H.ord.out ha hb))
    ⟨H.mono_two hil hz ha ha hc hd le_rfl hcd, h2⟩
  have heS : e ∈ S := H.ord.out ha hb he
  refine ⟨e, heS, he.1, he.2, H.stepLe_of_one hil ha heS hc hd hz (le_of_eq hge),
    H.stepLe_of_one hil.symm hc hd ha heS hz ?_⟩
  rw [update_comm hil.symm, update_comm hil.symm]
  exact ge_of_eq hge

/-- **A small step** in one coordinate, at most a given step up in another one.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `l`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hil`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`
* `hab`, `hcd`: `a < b` and `c < d`

The result is a point `e` of `S` in `(c, d]` such that the step `c → e` in `l` is at most the step
`a → b` in `i`. -/
theorem exists_small (H : SepData S Φ) {i l : ι} (hil : i ≠ l) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a < b) (hcd : c < d) :
    ∃ e ∈ S, c < e ∧ e ≤ d ∧ StepLe S Φ l c e i a b := by
  rcases H.stepLe_total hil.symm hc hd ha hb with h | h
  · exact ⟨d, hd, hcd, le_rfl, h⟩
  · obtain ⟨e, he, -, h2, h3, h4⟩ := H.exists_exact hil.symm hc hd ha hb hcd.le hab.le h
    exact ⟨e, he, H.lt_of_stepLe hil ha hb hc he hab h4, h2, h3⟩

/-- **A finite chain of small steps**: an interval in one coordinate is covered by finitely many
steps, each at most a given step up in another coordinate.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `l`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hil`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`
* `hab`, `hcd`: `a ≤ b` and `c < d`

The result is a chain `t` in `S` from `t 0 = a` to `t M = b` whose steps in `i` are at most the
step `c → d` in `l`. -/
theorem exists_chain (H : SepData S Φ) {i l : ι} (hil : i ≠ l) {a b c d : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≤ b) (hcd : c < d) :
    ∃ (M : ℕ) (t : ℕ → ℝ), t 0 = a ∧ t M = b ∧ (∀ k, t k ∈ S) ∧
      ∀ k, StepLe S Φ i (t k) (t (k + 1)) l c d := by
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  have hIS : ∀ t ∈ Icc a b, t ∈ S := fun t ht => H.ord.out ha hb ht
  have hg : ∀ e ∈ S, Continuous fun t : Icc a b =>
      Φ (update (update (fun _ : ι => a) i (t : ℝ)) l e) := fun e he =>
    ((H.cont_line i l hz he).mono hIS).comp_continuous continuous_subtype_val fun t => t.2
  obtain ⟨t, h0, hmono, ⟨M, hM⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun r : ℝ => {t : Icc a b | Φ (update (update (fun _ : ι => a) i (t : ℝ)) l c) < r ∧
      r < Φ (update (update (fun _ : ι => a) i (t : ℝ)) l d)})
    (fun r => (isOpen_lt (hg c hc) continuous_const).inter (isOpen_lt continuous_const (hg d hd)))
    (fun t _ => by
      obtain ⟨r, h1, h2⟩ := exists_between
        (H.mono l _ c d (upd hz (hIS t t.2) i) hc hd hcd)
      exact mem_iUnion.2 ⟨r, h1, h2⟩)
  refine ⟨M, fun k => t k, h0, hM M le_rfl, fun k => hIS _ (t k).2, fun k => ?_⟩
  obtain ⟨r, hr⟩ := hcov k
  have h1 := (hr (left_mem_Icc.2 (hmono k.le_succ))).2
  have h2 := (hr (right_mem_Icc.2 (hmono k.le_succ))).1
  exact H.stepLe_of_one hil (hIS _ (t k).2) (hIS _ (t (k + 1)).2) hc hd hz (h2.trans h1).le

/-! ### The unit of length -/

/-- one other coordinate decides `SmallR`.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `l`: coordinates
* `s`, `r`: the start of the units and their ends, one per coordinate
* `a`, `b`: points of `S`
* `H`, `hr`, `hs`: the hypotheses of Q1, and `r` is a ruler from `s ∈ S`
* `ha`, `hb`: the points are in `S`
* `hl`: the coordinate `l` differs from `i`
* `h`: the step `a → b` in `i` is at most the unit of `l`

The result: `SmallR S Φ s r i a b`. -/
theorem smallR_of_one (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hr : IsRuler S Φ s r) (hs : s ∈ S)
    {i l : ι} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hl : l ≠ i) (h : StepLe S Φ i a b l s (r l)) :
    SmallR S Φ s r i a b := fun l' hl' => by
  rcases eq_or_ne l' l with rfl | hne
  · exact h
  · exact H.stepLe_trans hl.symm hne.symm hl'.symm ha hb hs hs (hr.mem l') h (hr.eq l l' hne.symm)

/-- one other coordinate decides `BigR`.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `l`: coordinates
* `s`, `r`: the start of the units and their ends, one per coordinate
* `a`, `b`: points of `S`
* `H`, `hr`, `hs`: the hypotheses of Q1, and `r` is a ruler from `s ∈ S`
* `ha`, `hb`: the points are in `S`
* `hl`: the coordinate `l` differs from `i`
* `h`: the unit of `l` is at most the step `a → b` in `i`

The result: `BigR S Φ s r i a b`. -/
theorem bigR_of_one (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hr : IsRuler S Φ s r) (hs : s ∈ S)
    {i l : ι} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hl : l ≠ i) (h : StepLe S Φ l s (r l) i a b) :
    BigR S Φ s r i a b := fun l' hl' => by
  rcases eq_or_ne l' l with rfl | hne
  · exact h
  · exact H.stepLe_trans hne hl hl' hs (hr.mem l') hs ha hb (hr.eq l' l hne) h

/-- **The trade**: a step of at most one unit in one coordinate is at most a step of at least one
unit in another one.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `s`, `r`: the start of the units and their ends, one per coordinate
* `a`, `b`, `c`, `d`: points of `S`
* `H`, `hs`: the hypotheses of Q1, and the start `s` of the units is in `S`
* `hij`: the coordinates differ
* `ha`, `hb`, `hc`, `hd`: the points are in `S`
* `h1`, `h2`: `a → b` is at most one unit in `i`, `c → d` at least one unit in `j`

The result: `StepLe S Φ i a b j c d`. -/
theorem trade (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hs : s ∈ S) {i j : ι}
    (hij : i ≠ j) {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (h1 : SmallR S Φ s r i a b) (h2 : BigR S Φ s r j c d) : StepLe S Φ i a b j c d := by
  obtain ⟨l, hli, hlj⟩ := H.third i j
  exact H.stepLe_trans hli.symm hlj hij ha hb hs hc hd (h1 l hli) (h2 l hlj)

/-- the relations of a ruler are a step size.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `s`, `r`: the start of the units and their ends, one per coordinate
* `H`, `hr`, `hs`: the hypotheses of Q1, and `r` is a ruler from `s ∈ S`
* `i`: the coordinate

The result: `SmallR` and `BigR` in the coordinate `i` form a `StepPair`. -/
theorem stepPair (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hr : IsRuler S Φ s r) (hs : s ∈ S)
    (i : ι) : StepPair S (SmallR S Φ s r i) (BigR S Φ s r i) := by
  obtain ⟨l, hl, -⟩ := H.third i i
  have big_lt : ∀ a ∈ S, ∀ b ∈ S, BigR S Φ s r i a b → a < b := fun a ha b hb h =>
    H.lt_of_stepLe hl hs (hr.mem l) ha hb (hr.lt l) (h l hl)
  refine ⟨fun a ha l' hl' z hz => ?_, fun a ha a' ha' b hb haa h l' hl' => ?_,
    fun a ha a' ha' b hb haa h l' hl' => ?_, fun a ha b hb b' hb' hbb h l' hl' => ?_, big_lt,
    fun a ha c hc d hd h1 h2 => ?_, fun a ha b hb h => ?_⟩
  · exact H.mono_two hl'.symm hz ha ha hs (hr.mem l') le_rfl (hr.lt l').le
  · exact H.stepLe_mono hl'.symm ha ha' hb hb hs hs (hr.mem l') (hr.mem l') haa le_rfl le_rfl
      le_rfl (h l' hl')
  · exact H.stepLe_mono hl' hs hs (hr.mem l') (hr.mem l') ha ha' hb hb le_rfl le_rfl haa le_rfl
      (h l' hl')
  · exact H.stepLe_mono hl' hs hs (hr.mem l') (hr.mem l') ha ha hb hb' le_rfl le_rfl le_rfl hbb
      (h l' hl')
  · by_contra hcd
    have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
    have e1 := h1 l hl _ hz
    have e2 := h2 l hl _ hz
    rw [update_comm hl, update_comm hl] at e2
    have e3 := H.mono i _ d c (upd hz hs l) hd hc (not_le.1 hcd)
    rw [update_comm hl, update_comm hl] at e3
    exact absurd (e1.trans e2) (not_le.2 e3)
  · have h' : StepLe S Φ l s (r l) i a b :=
      (H.stepLe_total hl.symm ha hb hs (hr.mem l)).resolve_left fun h1 =>
        h (H.smallR_of_one hr hs ha hb hl h1)
    have hab := big_lt a ha b hb (H.bigR_of_one hr hs ha hb hl h')
    obtain ⟨e, he, -, h2, h3, h4⟩ :=
      H.exists_exact hl.symm ha hb hs (hr.mem l) hab.le (hr.lt l).le h'
    exact ⟨e, he, H.smallR_of_one hr hs ha he hl h3, H.bigR_of_one hr hs ha he hl h4, h2⟩

/-- **The comparison.** If every coordinate either goes up by at most `p k` units (and `q k = 0`)
or goes down by at least `q k` units (and `p k = 0`), and the units up are fewer than the units
down, then `Φ` falls.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `s`, `r`: the start of the units and their ends, one per coordinate
* `p`, `q`: numbers of units, one per coordinate
* `H`, `hr`, `hs`: the hypotheses of Q1, and `r` is a ruler from `s ∈ S`
* `N`: the number of the units up
* `x`, `x'`: the two points; `p`, `q`: the units up and down
* the unnamed hypotheses: the entries are in `S`; the counts of each coordinate, as a covering of
  `[x k, x' k]` or a packing in `[x' k, x k]`; the sum of `p` is `N`; `N` is less than that of `q`

The result: `Φ x' < Φ x`. -/
theorem lt_of_counts (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hr : IsRuler S Φ s r) (hs : s ∈ S)
    (N : ℕ) : ∀ (x x' : ι → ℝ) (p q : ι → ℕ), (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) →
      (∀ k, (q k = 0 ∧ covN S (SmallR S Φ s r k) (p k) (x k) (x' k)) ∨
        (p k = 0 ∧ packN S (BigR S Φ s r k) (q k) (x' k) (x k))) →
      ∑ k, p k = N → N < ∑ k, q k → Φ x' < Φ x := by
  have hP := H.stepPair hr hs
  have hsum : ∀ (f : ι → ℕ) (i : ι) (m : ℕ), f i = m + 1 →
      ∑ k, f k = ∑ k, update f i m k + 1 := fun f i m hm => by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) f, hm]
    omega
  induction N with
  | zero =>
    intro x x' p q hx hx' hpq hp hq
    have hle : ∀ k, x' k ≤ x k := fun k => by
      rcases hpq k with ⟨-, h⟩ | ⟨-, h⟩
      · rw [Finset.sum_eq_zero_iff.1 hp k (Finset.mem_univ k)] at h; exact h
      · exact packN_le (hP k) (hx k) h
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hq
    obtain ⟨-, h⟩ := (hpq j).resolve_left fun h => hj h.1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hm] at h
    obtain ⟨c, hc, h1, h2⟩ := packN_uncons (hP j) (hx' j) (hx j) h
    exact H.lt_all hx' hx hle
      (((hP j).bg_lt _ (hx' j) c hc h1).trans_le (packN_le (hP j) (hx j) h2))
  | succ N ih =>
    intro x x' p q hx hx' hpq hp hq
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hp
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hq
    obtain ⟨hqi, hci⟩ := (hpq i).resolve_right fun h => hi h.1
    obtain ⟨hpj, hkj⟩ := (hpq j).resolve_left fun h => hj h.1
    have hij : i ≠ j := fun h => hi (h ▸ hpj)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hm] at hci
    rw [hm'] at hkj
    obtain ⟨c, hc, h1, h2⟩ := hci
    obtain ⟨d, hd, h3, h4⟩ := hkj
    have ht : Φ (update (update x i c) j d) ≤ Φ x := by
      have := H.trade hs hij (hx i) hc hd (hx j) h1 h4 x hx
      rwa [update_eq_self, update_eq_self] at this
    have hsp := hsum p i m hm
    have hsq := hsum q j m' hm'
    refine (ih (update (update x i c) j d) x' (update p i m) (update q j m')
      (upd (upd hx hc i) hd j) hx' (fun k => ?_) (by omega) (by omega)).trans_le ht
    rcases eq_or_ne k i with rfl | hki
    · left
      rw [update_of_ne hij, update_self, update_of_ne hij, update_self]
      exact ⟨hqi, h2⟩
    · rcases eq_or_ne k j with rfl | hkj'
      · right
        rw [update_of_ne hki, update_self, update_self]
        exact ⟨hpj, h3⟩
      · rw [update_of_ne hki, update_of_ne hkj', update_of_ne hkj', update_of_ne hki]
        exact hpq k

end SepData

end SafeAgents

import Trial.GoalFree.RegBasics

/-!
# The regularised version: a seen lot between two situations (trial, for review)

A device for both halves of the proof that the axioms `RegAxioms` hold for no metric but
`regKlyubin ζ r` (`RegUnique.lean`), and for the same proof with other means (`MeanUnique.lean`).

* `either_eq`: after a seen lot between two situations power is the mean of the two powers.
* `partly_le`: a situation that yields another one with the chance `c`, and else one sure outcome,
  has at least the mean of the two powers. The volumes go along with the outcomes.
* `either_lot`, `either_le`: what both say under the shared axioms alone, for any mean.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `Situation.either`,
`sidesEquiv`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- **a seen lot between two situations**: with the chance `c` the first one comes, else the second.
Each keeps its share of the volumes.

* `c`: the chance of the first
* `S`, `T`: the situations

The result is a situation on the outcomes of both; a plan is one for each case. -/
noncomputable def Situation.either (c : ℝ) (S T : Situation) : Situation where
  Out := S.Out ⊕ T.Out
  menu := eitherLot c S.menu T.menu
  vol := Sum.elim (fun y => c * S.vol y) fun z => (1 - c) * T.vol z
  delay := Sum.elim S.delay T.delay

/-- it is a situation with its laws.

* `hS`, `hT`, `c0`, `c1`: `S.Ok`; `T.Ok`; `0 < c`; `c < 1`
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the property. -/
theorem ok_either {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    (S.either c T).Ok where
  menu := ok_eitherLot hS.menu hT.menu c0.le c1.le
  vol := Sum.rec (fun y => mul_pos c0 (hS.vol y)) fun z => mul_pos (sub_pos.2 c1) (hT.vol z)
  delay := Sum.rec hS.delay hT.delay

/-- the outcomes of the seen lot of `Situations.lean`, under the names used here.

* `S`, `T`: the situations

The result is the renaming. -/
def sidesEquiv (S T : Situation) : (Σ b : Bool, (cond b S T).Out) ≃ S.Out ⊕ T.Out where
  toFun z := match z with
    | ⟨true, y⟩ => Sum.inl y
    | ⟨false, y⟩ => Sum.inr y
  invFun := Sum.elim (fun y => ⟨true, y⟩) fun y => ⟨false, y⟩
  left_inv := by rintro ⟨_ | _, y⟩ <;> rfl
  right_inv := by rintro (y | y) <;> rfl

/-- **a seen lot between two situations is a lot as in `Situations.lean`**, over two cases.

* `hX`, `hS`, `hT`, `c0`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `0 < c`
* `c1`: `c < 1`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result: the chances of the two cases are positive and of sum 1, and the powers agree. -/
theorem either_lot (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) :
    (∀ b : Bool, 0 < cond b c (1 - c)) ∧ ∑ b : Bool, cond b c (1 - c) = 1 ∧
      X (S.either c T) = X (lot (fun b : Bool => cond b c (1 - c)) fun b => cond b S T) := by
  have g0 : ∀ b : Bool, 0 < cond b c (1 - c) := by
    rintro (_ | _)
    exacts [sub_pos.2 c1, c0]
  have g1 : ∑ b : Bool, cond b c (1 - c) = 1 := by
    rw [Fintype.sum_bool]
    show c + (1 - c) = 1
    ring
  refine ⟨g0, g1, eq_of_relabel hX (ok_lot g0 g1 (ok_cond hS hT)) (ok_either hS hT c0 c1)
    (sidesEquiv S T) ?_ ?_ (fun i => ?_) fun j => ?_⟩
  · rintro ⟨_ | _, y⟩ <;> rfl
  · rintro ⟨_ | _, y⟩ <;> rfl
  · refine ⟨fun b => match b with
      | true => i.1
      | false => i.2, ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl
  · refine ⟨(j true, j false), ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl

/-- **after a seen lot between two situations power is the mean of the two powers.**

* `hX`, `hS`, `hT`, `c0`: `GoalFree.RegAxioms X`; `S.Ok`; `T.Ok`; `0 < c`
* `c1`: `c < 1`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation. -/
theorem either_eq (hX : RegAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) : X (S.either c T) = c * X S + (1 - c) * X T := by
  obtain ⟨g0, g1, e⟩ := either_lot hX.shared hS hT c0 c1
  rw [e, hX.seenLotBits Bool _ _ g0 g1 (ok_cond hS hT), Fintype.sum_bool]
  rfl

/-- **what yields a situation with the chance `c`, and else one sure outcome, has at least the power
of the seen lot between the two.**

* `hX`, `hS`, `hT`, `c0`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `0 < c`
* `c1`, `a0`, `D0`: `c < 1`; `0 < a`; `0 ≤ D`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`: the situation that is used (implicit), with `hS`: its laws
* `T`: the situation that is yielded (implicit), with `hT`: its laws
* `c`: the chance (implicit), with `c0`, `c1`: strictly between 0 and 1
* `a`, `D`: the volume and the delay of the sure outcome for the other cases (implicit), with `a0`:
  positive, `D0`: not negative
* `f`: what each outcome of `S` stands for: an outcome of `T`, or the sure outcome
* `hv`, `hr`: the volumes of `S` go through it: to the share `c` of those of `T`, and to the share
  `1 − c` of the volume of the sure outcome
* `hd`: nothing comes earlier
* `h`: for each plan of `T` there is a plan of `S` which yields it with the chance `c`

The result is the inequality. -/
theorem either_le (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c a D : ℝ}
    (c0 : 0 < c) (c1 : c < 1) (a0 : 0 < a) (D0 : 0 ≤ D) (f : S.Out → T.Out ⊕ Unit)
    (hv : ∀ z, c * T.vol z = ∑ y, S.vol y * mergeBy f y (Sum.inl z))
    (hr : (1 - c) * a = ∑ y, S.vol y * mergeBy f y (Sum.inr ()))
    (hd : ∀ y, S.delay y ≤ Sum.elim T.delay (fun _ => D) (f y))
    (h : ∀ i, ∃ j, ∀ z, ∑ y, S.menu.law j y * mergeBy f y (Sum.inl z) = c * T.menu.law i z) :
    X (T.either c (sure a D)) ≤ X S := by
  refine le_of_merge hX hS (ok_either hT (ok_sure a0 D0) c0 c1) f ?_ hd fun i => ?_
  · rintro (z | z)
    exacts [hv z, hr]
  · obtain ⟨j, hj⟩ := h i.1
    refine ⟨j, ?_⟩
    have tot : ∑ z, ∑ y, S.menu.law j y * mergeBy f y z = 1 := by
      rw [Finset.sum_comm, ← (hS.menu j).2]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.mul_sum, (mergeBy_channel f).2 y, mul_one]
    rw [Fintype.sum_sum_type] at tot
    rintro (z | z)
    · exact (hj z).symm
    · have e1 : ∑ z, ∑ y, S.menu.law j y * mergeBy f y (Sum.inl z) = c := by
        rw [Finset.sum_congr rfl fun z _ => hj z, ← Finset.mul_sum, (hT.menu i.1).2, mul_one]
      have e2 : ∑ u : Unit, ∑ y, S.menu.law j y * mergeBy f y (Sum.inr u)
          = ∑ y, S.menu.law j y * mergeBy f y (Sum.inr z) := Fintype.sum_unique _
      rw [e1, e2] at tot
      exact (mul_one (1 - c)).trans (eq_sub_of_add_eq' tot).symm

/-- **what yields a situation with the chance `c`, and else one sure outcome, has at least the mean
of the two powers** (`either_le` with `either_eq`).

* `hX`, `hS`, `hT`, `c0`: `GoalFree.RegAxioms X`; `S.Ok`; `T.Ok`; `0 < c`
* `c1`, `a0`, `D0`: `c < 1`; `0 < a`; `0 ≤ D`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation that is used (implicit), with `hS`: its laws
* `T`: the situation that is yielded (implicit), with `hT`: its laws
* `c`: the chance (implicit), with `c0`, `c1`: strictly between 0 and 1
* `a`, `D`: the volume and the delay of the sure outcome for the other cases (implicit), with `a0`:
  positive, `D0`: not negative
* `f`: what each outcome of `S` stands for: an outcome of `T`, or the sure outcome
* `hv`, `hr`: the volumes of `S` go through it: to the share `c` of those of `T`, and to the share
  `1 − c` of the volume of the sure outcome
* `hd`: nothing comes earlier
* `h`: for each plan of `T` there is a plan of `S` which yields it with the chance `c`

The result is the inequality. -/
theorem partly_le (hX : RegAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c a D : ℝ}
    (c0 : 0 < c) (c1 : c < 1) (a0 : 0 < a) (D0 : 0 ≤ D) (f : S.Out → T.Out ⊕ Unit)
    (hv : ∀ z, c * T.vol z = ∑ y, S.vol y * mergeBy f y (Sum.inl z))
    (hr : (1 - c) * a = ∑ y, S.vol y * mergeBy f y (Sum.inr ()))
    (hd : ∀ y, S.delay y ≤ Sum.elim T.delay (fun _ => D) (f y))
    (h : ∀ i, ∃ j, ∀ z, ∑ y, S.menu.law j y * mergeBy f y (Sum.inl z) = c * T.menu.law i z) :
    c * X T + (1 - c) * X (sure a D) ≤ X S :=
  (either_eq hX hT (ok_sure a0 D0) c0 c1).symm.trans_le
    (either_le hX.shared hS hT c0 c1 a0 D0 f hv hr hd h)

end GoalFree

end SafeAgents

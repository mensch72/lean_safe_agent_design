import Trial.GoalFree.RegBasics

/-!
# The regularised version: a seen lot between two situations (trial, for review)

A device for both halves of the proof that the axioms `RegAxioms` hold for no metric but
`regKlyubin ζ r` (`RegUnique.lean`).

* `either_eq`: after a seen lot between two situations power is the mean of the two powers.
* `partly_le`: a situation that yields another one with the chance `c`, and else one sure outcome,
  has at least the mean of the two powers. The volumes go along with the outcomes.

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

/-- **after a seen lot between two situations power is the mean of the two powers.**

* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation. -/
theorem either_eq (hX : RegAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) : X (S.either c T) = c * X S + (1 - c) * X T := by
  have okC := ok_cond hS hT
  have g0 : ∀ b : Bool, 0 < cond b c (1 - c) := by
    rintro (_ | _)
    exacts [sub_pos.2 c1, c0]
  have g1 : ∑ b : Bool, cond b c (1 - c) = 1 := by
    rw [Fintype.sum_bool]
    show c + (1 - c) = 1
    ring
  have e := hX.seenLotBits Bool _ _ g0 g1 okC
  rw [Fintype.sum_bool] at e
  refine Eq.trans ?_ e
  refine eq_of_relabel hX.shared (ok_lot g0 g1 okC) (ok_either hS hT c0 c1) (sidesEquiv S T)
    ?_ ?_ (fun i => ?_) fun j => ?_
  · rintro ⟨_ | _, y⟩ <;> rfl
  · rintro ⟨_ | _, y⟩ <;> rfl
  · refine ⟨fun b => match b with
      | true => i.1
      | false => i.2, ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl
  · refine ⟨(j true, j false), ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl

/-- **what yields a situation with the chance `c`, and else one sure outcome, has at least the mean
of the two powers.**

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
    c * X T + (1 - c) * X (sure a D) ≤ X S := by
  have hU : (sure a D).Ok := ok_sure a0 D0
  rw [← either_eq hX hT hU c0 c1]
  refine le_of_merge hX.shared hS (ok_either hT hU c0 c1) f ?_ hd fun i => ?_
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

end GoalFree

end SafeAgents

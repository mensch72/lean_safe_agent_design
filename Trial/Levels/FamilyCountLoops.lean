import Trial.Levels.FamilyCountSum

/-!
# Trial: a well posed family whose value is no count (plan task 6.1)

Where the description can lead back to where it was, the joined system of the count can have exactly
one solution although the sum over the sequences of waypoints is infinite. The solution is then a
number without the meaning of a count, and it can be negative.

* `WellPosedIsCount`: the claim that the value of a well posed count family is nowhere negative, for
  sound models with finite play in each, `ζ ≥ 1`, positive inputs, and a discount below 1 on every
  move. It is false (`not_WellPosedIsCount`).
* Example `Loops`: at one state a human can choose between two exits, each of which it reaches for
  sure by its own action; a move is discounted by 9/10, all volumes are 1, `ζ = 2`, and both exits
  lead back to the state. The two terms add up to 81/50, so every round multiplies the number of
  goals by more than 1. The one solution is −50/31 at every place (`Loops.isValue_iff`), and the
  sums over sequences of bounded length are not bounded (`Loops.sums_unbounded`).

So for the count two questions are asked of a family: is it well posed, and is its value nowhere
negative (`ModelFamily.sums_bounded_iff`, `FamilyCountSum.lean`). For a quantity whose rows are
sub-probabilities the first implies the second (`ModelFamily.value_nonneg`,
`FamilyCountBounds.lean`).
-/

namespace SafeAgents

/-- the claim that the value of a well posed count family is nowhere negative, for finite families
of sound models with finite play in each, without a circle of hand-overs alone.

The result is a closed proposition; it is false (`not_WellPosedIsCount`). -/
def WellPosedIsCount : Prop :=
  ∀ (D H A Ar ι : Type) (St : ι → Type) [Finite ι] [∀ i, Finite (St i)]
    (M : (i : ι) → WayModel ℝ D H A Ar (St i)) (L : (i j : ι) → PartLink ℝ (St i) (St j))
    (ζ : ℝ) (p₀ : ι → ℝ) (disc : D → ℝ) (h : H) (r : PassRule ι St) (b : Place ι St → ℝ),
    (∀ i, (M i).RankLaw) → (∀ i, (M i).Sound) → (∀ i j, (L i j).EntryProb) → 1 ≤ ζ →
    (∀ i, 0 < p₀ i) → (∀ d, 0 < disc d ∧ disc d < 1) → (∀ p, 0 < b p) →
    (countFamily M L (termReal ζ) p₀ disc h).HandEnds r →
    WellPosed ℝ ((countFamily M L (termReal ζ) p₀ disc h).joinKern r) →
    ∀ p, 0 ≤ (countFamily M L (termReal ζ) p₀ disc h).value r b p

namespace Loops

/-- the model of the example: the state `none`, at which the human chooses, and two exits. The
action `c` leads to the exit `c` for sure; without an aim the human tosses a fair coin.

The result is a `WayModel` with one human, one robot action, one duration and all weights 1. -/
noncomputable def model : WayModel ℝ Unit Unit Bool Unit (Option Bool) where
  terminal x := x.isSome
  stateW _ := 1
  actW _ _ := 1
  ways _ x := if x = none then {(some false, some false), (some true, some true)} else ∅
  aimLaw _ _ _ := Meas.pure ()
  moveLaw _ := Meas.map (fun c => ((), some c)) EntryCount.Halves.law
  robotMenu _ := {()}
  moveLawOf _ _ := Meas.map (fun c => ((), some c)) EntryCount.Halves.law
  rank x := if x = none then 1 else 0

/-- play in the model ends after one move.

The result is `model.RankLaw`. -/
theorem model_rankLaw : model.RankLaw := by
  rintro (_ | c) hx h y hy
  · have hy' : y = (some false, some false) ∨ y = (some true, some true) := by
      simpa [model] using hy
    rcases hy' with rfl | rfl <;> simp [model]
  · simp [model] at hx

/-- the data of the model are sound.

The result is `model.Sound`. -/
theorem model_sound : model.Sound where
  stateW_pos _ := one_pos
  actW_pos _ _ := one_pos
  aim_sub _ _ _ := ⟨(Meas.isProb_pure ()).1, (Meas.isProb_pure ()).2.le⟩
  move_prob _ _ := EntryCount.Halves.law_isProb.map _
  menu_nonempty _ _ := ⟨(), Finset.mem_singleton_self ()⟩
  moveOf_prob _ _ _ _ := EntryCount.Halves.law_isProb.map _

/-- the link of the example: both exits lead back to the state `none`.

The two arguments are the indices of the models, of which there is one. The result is a link. -/
noncomputable def link (_ _ : Unit) : PartLink ℝ (Option Bool) (Option Bool) where
  same x y := x ≠ none ∧ y = none
  hand x := if x.isSome then some (Meas.pure none) else none

/-- the rule of the example: the link is used at the exits.

The result is a rule in the sense of `PassRule`. -/
def rule : PassRule Unit (fun _ => Option Bool) := fun p => if p.2.isSome then some () else none

/-- the family of the example, as the count of the human reads it: `ζ = 2`, the yardstick 1, and
the discount 9/10 for a move.

The result is a `ModelFamily` with one model. -/
noncomputable def fam : ModelFamily ℝ ℝ Unit (fun _ => Option Bool) :=
  countFamily (fun _ => model) link (termReal 2) (fun _ => 1) (fun _ => 9 / 10) ()

/-- the hand-over at an exit.

* `c`: the exit

The result is the law of the next place, the state `none` for sure. -/
theorem handAt_exit (c : Bool) :
    fam.handAt rule ⟨(), some c⟩ = some (Meas.map (Sigma.mk ()) (Meas.pure none)) :=
  fam.handAt_eq (j := ()) (by simp [rule]) (by simp [fam, countFamily, link])

/-- there is no hand-over at the state `none`.

The result is the equation. -/
theorem handAt_start : fam.handAt rule ⟨(), none⟩ = none := fam.handAt_none (by simp [rule])

/-- one step of the joined system from an exit.

* `c`: the exit
* `v`: a function on the places

The result is that its expectation is its value at the state `none`. -/
theorem expect_exit (c : Bool) (v : Place Unit (fun _ => Option Bool) → ℝ) :
    Meas.expect (fam.joinKern rule ⟨(), some c⟩) v = v ⟨(), none⟩ := by
  rw [ModelFamily.joinKern_hand _ (handAt_exit c), Meas.expect_map, Meas.expect_pure]

/-- the term of each of the two waypoints is 81/100.

* `c`: the action, and the exit it leads to

The result is the equation. -/
theorem wayTerm_eq (c : Bool) :
    model.wayTerm (termReal 2) 1 (fun _ => (9 / 10 : ℝ)) () none (some c, some c) = 81 / 100 := by
  have h1 : model.wayW () (some c, some c) = 1 := by simp [WayModel.wayW, model]
  have h2 : model.aimQ (fun _ => (9 / 10 : ℝ)) () none (some c, some c) = 9 / 10 := by
    simp [WayModel.aimQ, model, Meas.expect_pure]
  rw [WayModel.wayTerm, h1, h2, termReal, div_one, Real.one_rpow, one_mul]
  norm_num

/-- one step of the joined system from the state `none`.

* `v`: a function on the places

The result is that its expectation is 81/100 times the sum of its values at the two exits. -/
theorem expect_start (v : Place Unit (fun _ => Option Bool) → ℝ) :
    Meas.expect (fam.joinKern rule ⟨(), none⟩) v =
      81 / 100 * v ⟨(), some false⟩ + 81 / 100 * v ⟨(), some true⟩ := by
  rw [ModelFamily.joinKern_move _ handAt_start rfl, Meas.expect_map]
  refine (model.expect_countKern (termReal 2) 1 (fun _ => 9 / 10) () rfl _).trans ?_
  have hw : model.ways () none = {(some false, some false), (some true, some true)} := by
    simp [model]
  rw [hw, Finset.sum_pair (by simp), wayTerm_eq, wayTerm_eq]

/-- the family is well posed.

The result is that the joined system has exactly one solution for all constants. -/
theorem wellPosed : WellPosed ℝ (fam.joinKern rule) := by
  refine wellPosed_iff_zero.2 fun v hv => ?_
  have h0 := hv ⟨(), none⟩
  have h1 := hv ⟨(), some false⟩
  have h2 := hv ⟨(), some true⟩
  rw [expect_start] at h0
  rw [expect_exit] at h1 h2
  have h3 : v ⟨(), none⟩ = 0 := by linarith
  funext p
  obtain ⟨_, _ | _ | _⟩ := p
  · exact h3
  · exact h1.trans h3
  · exact h2.trans h3

/-- **The one solution is −50/31 at every place**, for all inputs, since no exit is left without a
link.

* `b`: the inputs
* `v`: the candidate

The result is the equivalence. -/
theorem isValue_iff (b v : Place Unit (fun _ => Option Bool) → ℝ) :
    fam.IsValue rule b v ↔ ∀ p, v p = -50 / 31 := by
  have hp : ∀ c, fam.joinPay rule b ⟨(), some c⟩ = 0 := fun c =>
    fam.joinPay_hand b (handAt_exit c)
  have hs : fam.joinPay rule b ⟨(), none⟩ = 1 := fam.joinPay_move b handAt_start rfl
  rw [ModelFamily.isValue_iff]
  constructor
  · intro hv
    have h0 := hv ⟨(), none⟩
    have h1 := hv ⟨(), some false⟩
    have h2 := hv ⟨(), some true⟩
    rw [expect_start, hs] at h0
    rw [expect_exit, hp, zero_add] at h1 h2
    have h3 : v ⟨(), none⟩ = -50 / 31 := by linarith
    rintro ⟨_, _ | _ | _⟩
    · exact h3
    · exact h1.trans h3
    · exact h2.trans h3
  · rintro hv ⟨_, _ | c⟩
    · rw [expect_start, hs, hv, hv, hv]; norm_num
    · rw [expect_exit, hp, hv, hv, zero_add]

/-- the hand-overs of the example do not form a circle of their own.

The result is `fam.HandEnds rule`. -/
theorem handEnds : fam.HandEnds rule := by
  refine ⟨fun p => if p.2 = none then 0 else 1, ?_⟩
  rintro ⟨_, _ | c⟩ ε hp q hq
  · rw [handAt_start] at hp; exact absurd hp (by simp)
  · rw [handAt_exit] at hp
    obtain rfl := Option.some.inj hp
    have hq' : q = ⟨(), none⟩ := by
      have := Finsupp.mapDomain_support hq
      simpa [Meas.pure, Finsupp.support_single] using this
    subst hq'
    simp

/-- **The sums over the sequences are not bounded.**

* `b`: the inputs

The result is the negation of the bound that a finite sum over all sequences needs. -/
theorem sums_unbounded (b : Place Unit (fun _ => Option Bool) → ℝ) :
    ¬ ∀ p, BddAbove (Set.range fun n =>
      cutSolve (fam.joinPay rule b) (fam.joinKern rule) 0 n p) := by
  intro h
  have hk : ∀ p, Meas.NonNeg (fam.joinKern rule p) := by
    rintro ⟨_, _ | c⟩
    · rw [ModelFamily.joinKern_move _ handAt_start rfl]
      have h1 : Meas.NonNeg (model.countKern (termReal 2) 1 (fun _ => 9 / 10) () none) := by
        refine WayModel.countKern_nonNeg (fun x y hy => ?_) none
        cases x with
        | none =>
          have hy' : y = (some false, some false) ∨ y = (some true, some true) := by
            simpa [model] using hy
          rcases hy' with rfl | rfl <;> · rw [wayTerm_eq]; norm_num
        | some c => simp [model] at hy
      exact Finsupp.mapDomain_nonneg h1
    · rw [ModelFamily.joinKern_hand _ (handAt_exit c)]
      exact ((Meas.isProb_pure _).map _).1
  have hc : ∀ p, 0 ≤ fam.joinPay rule b p := by
    rintro ⟨_, _ | c⟩
    · rw [fam.joinPay_move b handAt_start rfl]; exact zero_le_one
    · rw [fam.joinPay_hand b (handAt_exit c)]
  obtain ⟨v, h0, hv⟩ := (exists_nonneg_solution_iff hk hc).2 h
  have h1 := h0 ⟨(), none⟩
  rw [(isValue_iff b v).1 ((fam.isValue_iff rule b v).2 hv)] at h1
  norm_num at h1

end Loops

/-- **Well posed is not enough for a count.**

The result is the negation of `WellPosedIsCount`, by the example `Loops`. -/
theorem not_WellPosedIsCount : ¬ WellPosedIsCount := by
  intro h
  have h1 := h Unit Unit Bool Unit Unit (fun _ => Option Bool) (fun _ => Loops.model) Loops.link 2
    (fun _ => 1) (fun _ => 9 / 10) () Loops.rule (fun _ => 1) (fun _ => Loops.model_rankLaw)
    (fun _ => Loops.model_sound) (fun _ _ x ε hx => ?_) one_le_two (fun _ => one_pos)
    (fun _ => by norm_num) (fun _ => one_pos) Loops.handEnds Loops.wellPosed ⟨(), none⟩
  · have h2 := (Loops.isValue_iff (fun _ => 1) _).1
      (ModelFamily.value_isValue Loops.wellPosed fun _ => 1) ⟨(), none⟩
    have h3 : (0 : ℝ) ≤ -50 / 31 := h2 ▸ h1
    norm_num at h3
  · cases x with
    | none => simp [Loops.link] at hx
    | some c =>
      have : Meas.pure none = ε := by simpa [Loops.link] using hx
      exact this ▸ Meas.isProb_pure _

end SafeAgents

import Trial.Rules.LedgerLimits

/-!
# Two-person offers: the exact one-step value and a class distinction

The shortfall caused by action `a` of an offer `o` is `o.mean j - o.gain a j`.
For two persons, every finite-menu offer has an action whose two shortfalls are at most `G / 2`.
The symmetric `own` offer attains `G / 2` on both actions, so the exact one-step value from zero
shortfall is `G / 2`, even when arbitrary finite menus and lot laws are allowed.

The file also separates `own` offers from general two-action offers.  An `own` update always has
one nonpositive and one nonnegative coordinate.  The offer `bothOffer` instead has an update with
two strictly positive coordinates (and the opposite update with two strictly negative coordinates),
so its updates cannot be reproduced by `own` offers, even after renaming actions.
-/

namespace SafeAgents.Ledger.TwoPersonOffers

open Finset

variable {A : Type} [Fintype A]

/-- The mean of `x` under a finite law `p`. -/
def avg (p x : A → ℝ) : ℝ := ∑ a, p a * x a

/-- The larger of the two shortfalls caused by one action. -/
def pairLoss (p x y : A → ℝ) (a : A) : ℝ :=
  max (avg p x - x a) (avg p y - y a)

/-- The larger shortfall caused by an action of a two-person offer. -/
def oneStepLoss (o : Offer A Bool) (a : A) : ℝ :=
  pairLoss o.lot (fun a => o.gain a true) (fun a => o.gain a false) a

/-- The least larger shortfall over the actions of an offer. -/
noncomputable def oneStepValue [Nonempty A] (o : Offer A Bool) : ℝ :=
  oneStepLoss o (Finite.exists_min (oneStepLoss o)).choose

/-- The one-step value is no larger than the loss of any particular action. -/
theorem oneStepValue_le [Nonempty A] (o : Offer A Bool) (a : A) :
    oneStepValue o ≤ oneStepLoss o a :=
  (Finite.exists_min (oneStepLoss o)).choose_spec a

/-- A lower bound for every action is a lower bound for the one-step value. -/
theorem le_oneStepValue [Nonempty A] (o : Offer A Bool) {C : ℝ}
    (h : ∀ a, C ≤ oneStepLoss o a) : C ≤ oneStepValue o :=
  h _

/-- A weighted mean is at most some entry of the averaged function. -/
theorem exists_avg_le [Nonempty A] {p x : A → ℝ} (hp : IsLaw p) :
    ∃ a, avg p x ≤ x a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ x univ_nonempty
  refine ⟨a, ?_⟩
  calc
    avg p x ≤ ∑ b, p b * x a := by
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha b (mem_univ b)) (hp.1 b)
    _ = x a := by rw [← sum_mul, hp.2, one_mul]

/-- For two bounded gain functions, some action makes both shortfalls at most `G / 2`. -/
theorem exists_pairLoss_le_half [Nonempty A] {p x y : A → ℝ} (hp : IsLaw p) {G : ℝ}
    (hG : 0 ≤ G) (hx : ∀ a, 0 ≤ x a) (hxG : ∀ a, x a ≤ G)
    (hy : ∀ a, 0 ≤ y a) (hyG : ∀ a, y a ≤ G) :
    ∃ a, pairLoss p x y a ≤ G / 2 := by
  rcases le_total (avg p x) (G / 2) with hlow | hhigh
  · obtain ⟨a, ha⟩ := exists_avg_le (x := y) hp
    refine ⟨a, max_le ?_ ?_⟩
    · linarith [hx a]
    · linarith
  · rcases le_total (avg p y) (G / 2) with hlowy | hhighy
    · obtain ⟨a, ha⟩ := exists_avg_le (x := x) hp
      refine ⟨a, max_le ?_ ?_⟩
      · linarith
      · linarith [hy a]
    · obtain ⟨a, ha⟩ := exists_avg_le (x := fun a => x a + y a) hp
      have hsum : avg p x + avg p y ≤ x a + y a := by
        calc
          avg p x + avg p y = avg p (fun a => x a + y a) := by
            simp only [avg, mul_add, sum_add_distrib]
          _ ≤ x a + y a := ha
      refine ⟨a, max_le ?_ ?_⟩
      · linarith [hyG a]
      · linarith [hxG a]

/-- Every finite-menu two-person offer has an action with one-step value at most `G / 2`. -/
theorem oneStepValue_le_half [Nonempty A] {o : Offer A Bool} {G : ℝ} (hG : 0 ≤ G)
    (ho : o.Within G) : oneStepValue o ≤ G / 2 := by
  obtain ⟨a, ha⟩ := exists_pairLoss_le_half ho.law hG
    (fun a => ho.nonneg a true) (fun a => ho.le a true)
    (fun a => ho.nonneg a false) (fun a => ho.le a false)
  exact (oneStepValue_le o a).trans ha

/-- The symmetric one-person-help offer: both actions have chance `1 / 2`, and the selected
person receives `G`. -/
noncomputable def extreme (G : ℝ) : Offer Bool Bool :=
  own (fun _ => 1 / 2) (fun _ => G)

/-- The symmetric offer is valid. -/
theorem extreme_within {G : ℝ} (hG : 0 ≤ G) : (extreme G).Within G := by
  have hc : IsLaw (fun _ : Bool => (1 / 2 : ℝ)) := by
    constructor
    · intro a
      norm_num
    · simp
  unfold extreme
  exact own_within hc fun _ => ⟨hG, le_rfl⟩

/-- Both actions of the symmetric offer leave larger shortfall exactly `G / 2`. -/
theorem oneStepLoss_extreme {G : ℝ} (hG : 0 ≤ G) (a : Bool) :
    oneStepLoss (extreme G) a = G / 2 := by
  cases a
  · simp [oneStepLoss, pairLoss, avg, extreme, own]
    rw [max_eq_left (by linarith : 2⁻¹ * G - G ≤ 2⁻¹ * G)]
    ring
  · simp [oneStepLoss, pairLoss, avg, extreme, own]
    rw [max_eq_right (by linarith : 2⁻¹ * G - G ≤ 2⁻¹ * G)]
    ring

/-- The exact one-step value of the symmetric offer is `G / 2`. -/
theorem oneStepValue_extreme {G : ℝ} (hG : 0 ≤ G) :
    oneStepValue (extreme G) = G / 2 := by
  change oneStepLoss (extreme G) (Finite.exists_min (oneStepLoss (extreme G))).choose = G / 2
  exact oneStepLoss_extreme hG _

/-- The change in one person's shortfall under an action. -/
def shiftMean {A P : Type} [Fintype A] (o : Offer A P) (a : A) (j : P) : ℝ :=
  o.mean j - o.gain a j

/-- For `own`, `shiftMean` is the `shift` of `LedgerLimits`. -/
theorem shiftMean_own {P : Type} [DecidableEq P] [Fintype P] (c g : P → ℝ) (a j : P) :
    shiftMean (own c g) a j = shift c g a j := by
  rw [shiftMean, own_mean]
  rfl

/-- Every `own` update for two persons has coordinates of opposite signs (or a zero coordinate). -/
theorem own_shift_mul_nonpos {c g : Bool → ℝ} (hc : IsLaw c) (hg : ∀ j, 0 ≤ g j) (a : Bool) :
    shift c g a true * shift c g a false ≤ 0 := by
  have hsum : c true + c false = 1 := by simpa [Fintype.sum_bool] using hc.2
  have hc_le (j : Bool) : c j ≤ 1 := by
    cases j <;> linarith [hc.1 true, hc.1 false]
  have helped (j : Bool) : shift c g j j ≤ 0 := by
    rw [shift, ite_eq_left rfl, show c j * g j - g j = (c j - 1) * g j by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hc_le j]) (hg j)
  have other {a j : Bool} (h : a ≠ j) : 0 ≤ shift c g a j := by
    rw [shift, ite_eq_right h]
    simpa using mul_nonneg (hc.1 j) (hg j)
  cases a
  · exact mul_nonpos_of_nonneg_of_nonpos
      (other (a := false) (j := true) (by simp)) (helped false)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (helped true) (other (a := true) (j := false) (by simp))

/-- A general equal-lot two-action offer whose updates move both shortfalls in the same direction. -/
noncomputable def bothOffer (G : ℝ) : Offer Bool Bool where
  lot _ := 1 / 2
  gain a _ := if a then 0 else G

/-- `bothOffer` is valid. -/
theorem bothOffer_within {G : ℝ} (hG : 0 ≤ G) : (bothOffer G).Within G := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    norm_num [bothOffer]
  · simp [bothOffer]
  · intro a j
    cases a <;> simp [bothOffer, hG]
  · intro a j
    cases a <;> simp [bothOffer, hG]

/-- The first update of `bothOffer` has two strictly positive coordinates when `G > 0`. -/
theorem bothOffer_shift_pos {G : ℝ} (hG : 0 < G) (j : Bool) :
    0 < shiftMean (bothOffer G) true j := by
  cases j <;> simp [shiftMean, bothOffer, Offer.mean] <;> linarith

/-- No `own` offer can reproduce even the first update of `bothOffer`, under any action name. -/
theorem bothOffer_not_own {G : ℝ} (hG : 0 < G) :
    ¬ ∃ (c g : Bool → ℝ), IsLaw c ∧ (∀ j, 0 ≤ g j) ∧ ∃ b : Bool, ∀ j : Bool,
      shiftMean (bothOffer G) true j = shift c g b j := by
  rintro ⟨c, g, hc, hg, b, hb⟩
  have hp := mul_pos (bothOffer_shift_pos hG true) (bothOffer_shift_pos hG false)
  have hn := own_shift_mul_nonpos hc hg b
  rw [← hb true, ← hb false] at hn
  linarith

end SafeAgents.Ledger.TwoPersonOffers

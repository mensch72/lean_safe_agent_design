import Trial.Rules.LedgerTwoPersonOffers

/-!
# The finite-horizon two-person shortfall game

The state is the pair of accumulated shortfalls.  The adversary chooses a valid
two-action offer and the robot then chooses one of its two actions.  The terminal
cost is the larger shortfall.  This file defines the resulting minimax value and
proves its exact one-step value, monotonicity, and exponential-potential bounds.
-/

namespace SafeAgents.Ledger.TwoPersonValue

open Finset SafeAgents.Ledger.TwoPersonOffers

/-- Add the shortfall caused by an action to both coordinates of the state.
The first coordinate belongs to `true`, the second to `false`. -/
def move (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) : ℝ × ℝ :=
  (D.1 + shiftMean o a true, D.2 + shiftMean o a false)

/-- The possible continuation values after one adversarial offer. -/
noncomputable def nextValues (G : ℝ) (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) : Set ℝ :=
  {x | ∃ o : Offer Bool Bool, o.Within G ∧
    x = min (v (move D o false)) (v (move D o true))}

/-- The finite-horizon minimax value of the two-person shortfall game. -/
noncomputable def value (G : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, D => max D.1 D.2
  | n + 1, D => sSup (nextValues G (value G n) D)

/-- The offer with a fair lot and no gains.  It lets the adversary consume a
step without changing the state. -/
noncomputable def zeroOffer : Offer Bool Bool where
  lot _ := 1 / 2
  gain _ _ := 0

theorem zeroOffer_within {G : ℝ} (hG : 0 ≤ G) : zeroOffer.Within G := by
  refine ⟨⟨fun _ => by norm_num [zeroOffer], ?_⟩, fun _ _ => by simp [zeroOffer],
    fun _ _ => by simp [zeroOffer, hG]⟩
  simp [zeroOffer]

theorem move_zeroOffer (D : ℝ × ℝ) (a : Bool) : move D zeroOffer a = D := by
  apply Prod.ext <;> simp [move, shiftMean, zeroOffer, Offer.mean]

theorem nextValues_nonempty {G : ℝ} (hG : 0 ≤ G) (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) :
    (nextValues G v D).Nonempty := by
  refine ⟨v D, zeroOffer, zeroOffer_within hG, ?_⟩
  rw [move_zeroOffer, move_zeroOffer, min_self]

/-- The larger shortfall caused by one action, measured from the origin. -/
def originLoss (o : Offer Bool Bool) (a : Bool) : ℝ :=
  max (shiftMean o a true) (shiftMean o a false)

theorem originLoss_eq_oneStepLoss (o : Offer Bool Bool) (a : Bool) :
    originLoss o a = oneStepLoss o a := by
  rfl

theorem value_zero_move {G : ℝ} (o : Offer Bool Bool) (a : Bool) :
    value G 0 (move (0, 0) o a) = oneStepLoss o a := by
  simp only [value, move, zero_add]
  exact originLoss_eq_oneStepLoss o a

theorem min_oneStepLoss (o : Offer Bool Bool) :
    min (oneStepLoss o false) (oneStepLoss o true) = oneStepValue o := by
  apply le_antisymm
  · unfold oneStepValue
    cases h : (Finite.exists_min (oneStepLoss o)).choose with
    | false => exact min_le_left _ _
    | true => exact min_le_right _ _
  · exact le_min (oneStepValue_le o false) (oneStepValue_le o true)

/-- For all valid two-action offers, the exact one-step minimax value at the
origin is `G / 2`. -/
theorem value_one_origin {G : ℝ} (hG : 0 ≤ G) : value G 1 (0, 0) = G / 2 := by
  let S := nextValues G (value G 0) (0, 0)
  change sSup S = G / 2
  have hbound : ∀ x ∈ S, x ≤ G / 2 := by
    rintro x ⟨o, ho, rfl⟩
    rw [value_zero_move, value_zero_move, min_oneStepLoss]
    exact oneStepValue_le_half hG ho
  have hmem : (G / 2) ∈ S := by
    refine ⟨extreme G, extreme_within hG, ?_⟩
    rw [value_zero_move, value_zero_move, min_oneStepLoss, oneStepValue_extreme hG]
  exact le_antisymm (csSup_le (nextValues_nonempty hG _ _) hbound)
    (le_csSup ⟨G / 2, hbound⟩ hmem)

theorem mean_nonneg {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (j : Bool) :
    0 ≤ o.mean j := by
  exact sum_nonneg fun a _ => mul_nonneg (ho.law.1 a) (ho.nonneg a j)

theorem mean_le {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (j : Bool) :
    o.mean j ≤ G := by
  calc
    o.mean j = ∑ a, o.lot a * o.gain a j := rfl
    _ ≤ ∑ a, o.lot a * G := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ho.le a j) (ho.law.1 a)
    _ = G := by rw [← sum_mul, ho.law.2, one_mul]

theorem abs_shiftMean_le {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (a j : Bool) : |shiftMean o a j| ≤ G := by
  rw [abs_le]
  constructor
  · dsimp only [shiftMean]
    linarith [mean_nonneg ho j, ho.le a j]
  · dsimp only [shiftMean]
    linarith [mean_le ho j, ho.nonneg a j]

/-- The supremum norm of a pair of shortfalls. -/
noncomputable def norm (D : ℝ × ℝ) : ℝ := max |D.1| |D.2|

theorem norm_move_le {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (D : ℝ × ℝ) (a : Bool) : norm (move D o a) ≤ norm D + G := by
  unfold norm move
  apply max_le
  · calc
      |D.1 + shiftMean o a true| ≤ |D.1| + |shiftMean o a true| := abs_add_le _ _
      _ ≤ |D.1| + G := add_le_add le_rfl (abs_shiftMean_le ho a true)
      _ ≤ max |D.1| |D.2| + G := add_le_add (le_max_left _ _) le_rfl
  · calc
      |D.2 + shiftMean o a false| ≤ |D.2| + |shiftMean o a false| := abs_add_le _ _
      _ ≤ |D.2| + G := add_le_add le_rfl (abs_shiftMean_le ho a false)
      _ ≤ max |D.1| |D.2| + G := add_le_add (le_max_right _ _) le_rfl

theorem neg_norm_le_fst (D : ℝ × ℝ) : -norm D ≤ D.1 := by
  have h : |D.1| ≤ norm D := le_max_left _ _
  linarith [neg_abs_le D.1]

theorem neg_norm_le_snd (D : ℝ × ℝ) : -norm D ≤ D.2 := by
  have h : |D.2| ≤ norm D := le_max_right _ _
  linarith [neg_abs_le D.2]

theorem fst_le_norm (D : ℝ × ℝ) : D.1 ≤ norm D :=
  (le_abs_self D.1).trans (le_max_left _ _)

theorem snd_le_norm (D : ℝ × ℝ) : D.2 ≤ norm D :=
  (le_abs_self D.2).trans (le_max_right _ _)

/-- A crude linear bound, used to show that every supremum in the recursion is
bounded above. -/
theorem value_bounds {G : ℝ} (hG : 0 ≤ G) : ∀ (n : ℕ) (D : ℝ × ℝ),
    -(norm D + (n : ℝ) * G) ≤ value G n D ∧ value G n D ≤ norm D + (n : ℝ) * G
  | 0, D => by
    simp only [value, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨(neg_norm_le_fst D).trans (le_max_left _ _),
      max_le (fst_le_norm D) (snd_le_norm D)⟩
  | n + 1, D => by
    let S := nextValues G (value G n) D
    change -(norm D + (↑(n + 1) : ℝ) * G) ≤ sSup S ∧
      sSup S ≤ norm D + (↑(n + 1) : ℝ) * G
    have hne : S.Nonempty := nextValues_nonempty hG _ _
    have hup : ∀ x ∈ S, x ≤ norm D + (↑(n + 1) : ℝ) * G := by
      rintro x ⟨o, ho, rfl⟩
      calc
        min (value G n (move D o false)) (value G n (move D o true)) ≤
            value G n (move D o false) := min_le_left _ _
        _ ≤ norm (move D o false) + (n : ℝ) * G := (value_bounds hG n _).2
        _ ≤ (norm D + G) + (n : ℝ) * G :=
          add_le_add (norm_move_le ho D false) le_rfl
        _ = norm D + (↑(n + 1) : ℝ) * G := by push_cast; ring
    have hbdd : BddAbove S := ⟨_, hup⟩
    have hzero : value G n D ∈ S := by
      refine ⟨zeroOffer, zeroOffer_within hG, ?_⟩
      rw [move_zeroOffer, move_zeroOffer, min_self]
    constructor
    · have hlow := (value_bounds hG n D).1
      have hle : value G n D ≤ sSup S := le_csSup hbdd hzero
      have heq : norm D + (↑(n + 1) : ℝ) * G = (norm D + (n : ℝ) * G) + G := by
        push_cast
        ring
      rw [heq]
      linarith
    · exact csSup_le hne hup

theorem nextValues_bddAbove {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    BddAbove (nextValues G (value G n) D) := by
  refine ⟨norm D + (↑(n + 1) : ℝ) * G, ?_⟩
  rintro x ⟨o, ho, rfl⟩
  calc
    min (value G n (move D o false)) (value G n (move D o true)) ≤
        value G n (move D o false) := min_le_left _ _
    _ ≤ norm (move D o false) + (n : ℝ) * G := (value_bounds hG n _).2
    _ ≤ (norm D + G) + (n : ℝ) * G := add_le_add (norm_move_le ho D false) le_rfl
    _ = norm D + (↑(n + 1) : ℝ) * G := by push_cast; ring

/-- The value is coordinatewise monotone in the accumulated shortfalls. -/
theorem value_mono {G : ℝ} (hG : 0 ≤ G) (n : ℕ) {D E : ℝ × ℝ}
    (h1 : D.1 ≤ E.1) (h2 : D.2 ≤ E.2) : value G n D ≤ value G n E := by
  induction n generalizing D E with
  | zero => exact max_le_max h1 h2
  | succ n ih =>
    change sSup (nextValues G (value G n) D) ≤ sSup (nextValues G (value G n) E)
    apply csSup_le (nextValues_nonempty hG _ _)
    rintro x ⟨o, ho, rfl⟩
    have hf : value G n (move D o false) ≤ value G n (move E o false) := by
      apply ih <;> dsimp only [move] <;> linarith
    have ht : value G n (move D o true) ≤ value G n (move E o true) := by
      apply ih <;> dsimp only [move] <;> linarith
    have hmem : min (value G n (move E o false)) (value G n (move E o true)) ∈
        nextValues G (value G n) E := ⟨o, ho, rfl⟩
    exact (min_le_min hf ht).trans (le_csSup (nextValues_bddAbove hG n E) hmem)

/-- A zero offer shows that lengthening the horizon cannot decrease the value. -/
theorem value_horizon_mono {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    value G n D ≤ value G (n + 1) D := by
  change value G n D ≤ sSup (nextValues G (value G n) D)
  apply le_csSup (nextValues_bddAbove hG n D)
  refine ⟨zeroOffer, zeroOffer_within hG, ?_⟩
  rw [move_zeroOffer, move_zeroOffer, min_self]

/-- The adversary can always preserve the current larger shortfall. -/
theorem max_le_value {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    max D.1 D.2 ≤ value G n D := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (value_horizon_mono hG n D)

/-- The two-person exponential potential. -/
noncomputable def potential (lam : ℝ) (D : ℝ × ℝ) : ℝ :=
  Real.exp (lam * D.1) + Real.exp (lam * D.2)

theorem potential_pos (lam : ℝ) (D : ℝ × ℝ) : 0 < potential lam D := by
  unfold potential
  positivity

/-- Read a pair as a function on the two persons, with `true` first. -/
def vec (D : ℝ × ℝ) : Bool → ℝ
  | true => D.1
  | false => D.2

theorem potential_eq_lack (lam : ℝ) (D : ℝ × ℝ) :
    potential lam D = lack lam 1 (vec D) (fun _ => 0) := by
  simp [potential, lack, vec]

theorem potential_move_eq_lack (lam : ℝ) (D : ℝ × ℝ)
    (o : Offer Bool Bool) (a : Bool) :
    potential lam (move D o a) =
      lack lam 1 (fun j => vec D j + o.mean j) (fun j => 0 + o.gain a j) := by
  simp only [potential, lack, vec, move, shiftMean, Fintype.sum_bool]
  ring_nf

/-- Some action multiplies the exponential potential by at most the Hoeffding
factor.  This is the one-step supermartingale estimate for the shortfall game. -/
theorem exists_potential_le {G lam : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (D : ℝ × ℝ) : ∃ a : Bool,
      potential lam (move D o a) ≤ potential lam D * Real.exp (lam ^ 2 * G ^ 2 / 8) := by
  let d := vec D
  let z : Bool → ℝ := fun _ => 0
  let a := pick lam 1 d z o
  refine ⟨a, ?_⟩
  have h := lack_pick (lam := lam) (θ := 1) (c := Real.exp (lam ^ 2 * G ^ 2 / 8))
    d z ho.law (fun j => by
      simpa only [one_mul, Offer.mean] using
        (exp_mean_le_eighth (p := o.lot) (X := fun a => o.gain a j) ho.law
          (fun a b => by linarith [ho.le a j, ho.nonneg b j]) lam))
  rw [potential_move_eq_lack, potential_eq_lack]
  simpa only [a, d, z] using h

/-- Iterating the one-step potential estimate bounds the finite-horizon value.
The second term is the accumulated Hoeffding increment. -/
theorem value_le_log_potential {G lam : ℝ} (hG : 0 ≤ G) (hl : 0 < lam) :
    ∀ (n : ℕ) (D : ℝ × ℝ), value G n D ≤
      (Real.log (potential lam D) + (n : ℝ) * (lam ^ 2 * G ^ 2 / 8)) / lam
  | 0, D => by
    simp only [value, Nat.cast_zero, zero_mul, add_zero]
    apply max_le
    · rw [le_div_iff₀ hl, mul_comm]
      apply (Real.le_log_iff_exp_le (potential_pos lam D)).2
      dsimp only [potential]
      linarith [Real.exp_pos (lam * D.2)]
    · rw [le_div_iff₀ hl, mul_comm]
      apply (Real.le_log_iff_exp_le (potential_pos lam D)).2
      dsimp only [potential]
      linarith [Real.exp_pos (lam * D.1)]
  | n + 1, D => by
    let S := nextValues G (value G n) D
    change sSup S ≤ (Real.log (potential lam D) +
      (↑(n + 1) : ℝ) * (lam ^ 2 * G ^ 2 / 8)) / lam
    apply csSup_le (nextValues_nonempty hG _ _)
    rintro x ⟨o, ho, rfl⟩
    obtain ⟨a, ha⟩ := exists_potential_le (lam := lam) ho D
    have hmin : min (value G n (move D o false)) (value G n (move D o true)) ≤
        value G n (move D o a) := by
      cases a with
      | false => exact min_le_left _ _
      | true => exact min_le_right _ _
    refine hmin.trans ((value_le_log_potential hG hl n _).trans ?_)
    have hlog := Real.log_le_log (potential_pos lam (move D o a)) ha
    rw [Real.log_mul (potential_pos lam D).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hnum : Real.log (potential lam (move D o a)) +
        (n : ℝ) * (lam ^ 2 * G ^ 2 / 8) ≤ Real.log (potential lam D) +
        (↑(n + 1) : ℝ) * (lam ^ 2 * G ^ 2 / 8) := by
      have heq : Real.log (potential lam D) +
          (↑(n + 1) : ℝ) * (lam ^ 2 * G ^ 2 / 8) =
          (Real.log (potential lam D) + lam ^ 2 * G ^ 2 / 8) +
            (n : ℝ) * (lam ^ 2 * G ^ 2 / 8) := by
        push_cast
        ring
      rw [heq]
      exact add_le_add hlog le_rfl
    exact div_le_div_of_nonneg_right hnum hl.le

/-- At the origin, optimizing the potential strength gives the explicit
`G * sqrt (n * log 2 / 2)` bound for the game value. -/
theorem value_sqrt {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    value G n (0, 0) ≤ G * Real.sqrt ((n : ℝ) * Real.log 2 / 2) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set L := Real.log 2 with hL
  have L0 : 0 < L := by rw [hL]; exact Real.log_pos (by norm_num)
  set r := Real.sqrt ((n : ℝ) * L / 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r * r = (n : ℝ) * L / 2 := Real.mul_self_sqrt (by positivity)
  set lam := 4 * r / ((n : ℝ) * G) with hlam
  have hl : 0 < lam := by rw [hlam]; positivity
  have h := value_le_log_potential (G := G) (lam := lam) hG.le hl n (0, 0)
  have hpot : potential lam (0, 0) = 2 := by norm_num [potential]
  rw [hpot, ← hL] at h
  have h2 : (L + (n : ℝ) * (lam ^ 2 * G ^ 2 / 8)) / lam = G * r := by
    have e : L = 2 * (r * r) / (n : ℝ) := by rw [r2]; field_simp
    rw [e, hlam]
    field_simp
    ring
  rw [h2] at h
  exact h

end SafeAgents.Ledger.TwoPersonValue

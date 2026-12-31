import Trial.Rules.LedgerTwoPersonValue
import Trial.Rules.LedgerMany

set_option linter.unusedSectionVars false

/-!
# Finite-horizon shortfall values for finitely many persons

This file defines the two-action minimax value for an arbitrary finite nonempty
person type. The upper bound is the sum-of-exponentials potential argument.
The lower bound transfers the existing policy-dependent two-kind and
many-person constructions to the minimax value by using a robot policy derived
from the value function.
-/

namespace SafeAgents.Ledger.ManyPersonValue

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers

variable {P : Type} [Fintype P] [Nonempty P]

/-- Add the shortfall caused by an action to every coordinate of the state. -/
def move (D : P → ℝ) (o : Offer Bool P) (a : Bool) : P → ℝ :=
  fun j => D j + shiftMean o a j

/-- The possible continuation values after one adversarial offer. -/
noncomputable def nextValues (G : ℝ) (v : (P → ℝ) → ℝ) (D : P → ℝ) : Set ℝ :=
  {x | ∃ o : Offer Bool P, o.Within G ∧
    x = min (v (move D o false)) (v (move D o true))}

/-- The largest current shortfall. -/
noncomputable def terminal (D : P → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty D

theorem le_terminal (D : P → ℝ) (j : P) : D j ≤ terminal D := by
  exact Finset.le_sup' D (Finset.mem_univ j)

theorem terminal_le (D : P → ℝ) {C : ℝ} (h : ∀ j, D j ≤ C) : terminal D ≤ C := by
  apply Finset.sup'_le
  intro j _
  exact h j

/-- The finite-horizon minimax value of the shortfall game. -/
noncomputable def value (G : ℝ) : ℕ → (P → ℝ) → ℝ
  | 0, D => terminal D
  | n + 1, D => sSup (nextValues G (value G n) D)

/-- The fair lot with zero gains consumes a step without changing the state. -/
noncomputable def zeroOffer : Offer Bool P where
  lot _ := 1 / 2
  gain _ _ := 0

theorem zeroOffer_within {G : ℝ} (hG : 0 ≤ G) : (zeroOffer : Offer Bool P).Within G := by
  refine ⟨⟨fun _ => by norm_num [zeroOffer], ?_⟩, fun _ _ => by simp [zeroOffer],
    fun _ _ => by simp [zeroOffer, hG]⟩
  simp [zeroOffer]

theorem move_zeroOffer (D : P → ℝ) (a : Bool) : move D zeroOffer a = D := by
  funext j
  simp [move, shiftMean, zeroOffer, Offer.mean]

theorem nextValues_nonempty {G : ℝ} (hG : 0 ≤ G) (v : (P → ℝ) → ℝ) (D : P → ℝ) :
    (nextValues G v D).Nonempty := by
  refine ⟨v D, zeroOffer, zeroOffer_within hG, ?_⟩
  rw [move_zeroOffer, move_zeroOffer, min_self]

theorem mean_nonneg {G : ℝ} {o : Offer Bool P} (ho : o.Within G) (j : P) :
    0 ≤ o.mean j := by
  exact sum_nonneg fun a _ => mul_nonneg (ho.law.1 a) (ho.nonneg a j)

theorem mean_le {G : ℝ} {o : Offer Bool P} (ho : o.Within G) (j : P) :
    o.mean j ≤ G := by
  calc
    o.mean j = ∑ a, o.lot a * o.gain a j := rfl
    _ ≤ ∑ a, o.lot a * G := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ho.le a j) (ho.law.1 a)
    _ = G := by rw [← sum_mul, ho.law.2, one_mul]

theorem abs_shiftMean_le {G : ℝ} {o : Offer Bool P} (ho : o.Within G)
    (a : Bool) (j : P) : |shiftMean o a j| ≤ G := by
  rw [abs_le]
  constructor
  · dsimp only [shiftMean]
    linarith [mean_nonneg ho j, ho.le a j]
  · dsimp only [shiftMean]
    linarith [mean_le ho j, ho.nonneg a j]

/-- The sum of the absolute shortfalls, used only for crude boundedness. -/
noncomputable def norm (D : P → ℝ) : ℝ := ∑ j, |D j|

theorem abs_le_norm (D : P → ℝ) (j : P) : |D j| ≤ norm D := by
  exact Finset.single_le_sum (fun i _ => abs_nonneg (D i)) (Finset.mem_univ j)

theorem neg_norm_le (D : P → ℝ) (j : P) : -norm D ≤ D j := by
  have h := abs_le_norm D j
  linarith [neg_abs_le (D j)]

theorem le_norm (D : P → ℝ) (j : P) : D j ≤ norm D := by
  exact (le_abs_self (D j)).trans (abs_le_norm D j)

theorem norm_move_le {G : ℝ} {o : Offer Bool P} (ho : o.Within G)
    (D : P → ℝ) (a : Bool) : norm (move D o a) ≤ norm D + (Fintype.card P : ℝ) * G := by
  unfold norm move
  calc
    (∑ j, |D j + shiftMean o a j|) ≤ ∑ j, (|D j| + G) := by
      apply sum_le_sum
      intro j _
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_shiftMean_le ho a j))
    _ = (∑ j, |D j|) + (Fintype.card P : ℝ) * G := by
      rw [sum_add_distrib]
      simp [mul_comm]

/-- A crude linear bound, which also shows that every supremum is bounded above. -/
theorem value_bounds {G : ℝ} (hG : 0 ≤ G) : ∀ (n : ℕ) (D : P → ℝ),
    -(norm D + (n : ℝ) * (Fintype.card P : ℝ) * G) ≤ value G n D ∧
      value G n D ≤ norm D + (n : ℝ) * (Fintype.card P : ℝ) * G
  | 0, D => by
    simp only [value, Nat.cast_zero, zero_mul, add_zero]
    constructor
    · exact (neg_norm_le D (Classical.arbitrary P)).trans (le_terminal D _)
    · exact terminal_le D (le_norm D)
  | n + 1, D => by
    let S := nextValues G (value G n) D
    change -(norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G) ≤ sSup S ∧
      sSup S ≤ norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G
    have hne : S.Nonempty := nextValues_nonempty hG _ _
    have hup : ∀ x ∈ S, x ≤ norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G := by
      rintro x ⟨o, ho, rfl⟩
      calc
        min (value G n (move D o false)) (value G n (move D o true)) ≤
            value G n (move D o false) := min_le_left _ _
        _ ≤ norm (move D o false) + (n : ℝ) * (Fintype.card P : ℝ) * G :=
          (value_bounds hG n _).2
        _ ≤ (norm D + (Fintype.card P : ℝ) * G) +
            (n : ℝ) * (Fintype.card P : ℝ) * G :=
          add_le_add (norm_move_le ho D false) le_rfl
        _ = norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G := by
          push_cast
          ring
    have hbdd : BddAbove S := ⟨_, hup⟩
    have hzero : value G n D ∈ S := by
      refine ⟨zeroOffer, zeroOffer_within hG, ?_⟩
      rw [move_zeroOffer, move_zeroOffer, min_self]
    constructor
    · have hle : value G n D ≤ sSup S := le_csSup hbdd hzero
      have hlow := (value_bounds hG n D).1
      have heq : norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G =
          (norm D + (n : ℝ) * (Fintype.card P : ℝ) * G) +
            (Fintype.card P : ℝ) * G := by
        push_cast
        ring
      rw [heq]
      have hstep : 0 ≤ (Fintype.card P : ℝ) * G := by positivity
      linarith
    · exact csSup_le hne hup

theorem nextValues_bddAbove {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : P → ℝ) :
    BddAbove (nextValues G (value G n) D) := by
  refine ⟨norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G, ?_⟩
  rintro x ⟨o, ho, rfl⟩
  calc
    min (value G n (move D o false)) (value G n (move D o true)) ≤
        value G n (move D o false) := min_le_left _ _
    _ ≤ norm (move D o false) + (n : ℝ) * (Fintype.card P : ℝ) * G :=
      (value_bounds hG n _).2
    _ ≤ (norm D + (Fintype.card P : ℝ) * G) +
        (n : ℝ) * (Fintype.card P : ℝ) * G :=
      add_le_add (norm_move_le ho D false) le_rfl
    _ = norm D + (↑(n + 1) : ℝ) * (Fintype.card P : ℝ) * G := by
      push_cast
      ring

theorem value_horizon_mono {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : P → ℝ) :
    value G n D ≤ value G (n + 1) D := by
  change value G n D ≤ sSup (nextValues G (value G n) D)
  apply le_csSup (nextValues_bddAbove hG n D)
  refine ⟨zeroOffer, zeroOffer_within hG, ?_⟩
  rw [move_zeroOffer, move_zeroOffer, min_self]

theorem terminal_le_value {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : P → ℝ) :
    terminal D ≤ value G n D := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (value_horizon_mono hG n D)

/-- The sum-of-exponentials potential on the shortfall state. -/
noncomputable def potential (lam : ℝ) (D : P → ℝ) : ℝ :=
  ∑ j, Real.exp (lam * D j)

theorem potential_pos (lam : ℝ) (D : P → ℝ) : 0 < potential lam D := by
  unfold potential
  exact Finset.sum_pos (fun j _ => Real.exp_pos (lam * D j)) Finset.univ_nonempty

theorem potential_eq_lack (lam : ℝ) (D : P → ℝ) :
    potential lam D = lack lam 1 D (fun _ => 0) := by
  simp [potential, lack]

theorem potential_move_eq_lack (lam : ℝ) (D : P → ℝ)
    (o : Offer Bool P) (a : Bool) :
    potential lam (move D o a) =
      lack lam 1 (fun j => D j + o.mean j) (fun j => 0 + o.gain a j) := by
  unfold potential lack move shiftMean
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- Some action multiplies the exponential potential by at most the Hoeffding factor. -/
theorem exists_potential_le {G lam : ℝ} {o : Offer Bool P} (ho : o.Within G)
    (D : P → ℝ) : ∃ a : Bool,
      potential lam (move D o a) ≤ potential lam D * Real.exp (lam ^ 2 * G ^ 2 / 8) := by
  let a := pick lam 1 D (fun _ => 0) o
  refine ⟨a, ?_⟩
  have h := lack_pick (lam := lam) (θ := 1) (c := Real.exp (lam ^ 2 * G ^ 2 / 8))
    D (fun _ => 0) ho.law (fun j => by
      simpa only [one_mul, Offer.mean] using
        (exp_mean_le_eighth (p := o.lot) (X := fun a => o.gain a j) ho.law
          (fun a b => by linarith [ho.le a j, ho.nonneg b j]) lam))
  rw [potential_move_eq_lack, potential_eq_lack]
  simpa only [a] using h

/-- Iterating the one-step potential estimate bounds the finite-horizon value. -/
theorem value_le_log_potential {G lam : ℝ} (hG : 0 ≤ G) (hl : 0 < lam) :
    ∀ (n : ℕ) (D : P → ℝ), value G n D ≤
      (Real.log (potential lam D) + (n : ℝ) * (lam ^ 2 * G ^ 2 / 8)) / lam
  | 0, D => by
    simp only [value, Nat.cast_zero, zero_mul, add_zero]
    apply terminal_le
    intro j
    rw [le_div_iff₀ hl, mul_comm]
    apply (Real.le_log_iff_exp_le (potential_pos lam D)).2
    unfold potential
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos (lam * D i)).le) (Finset.mem_univ j)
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
`G * sqrt (n * log |P| / 2)` bound for the game value. -/
theorem value_sqrt {G : ℝ} (hG : 0 < G) (hP : 2 ≤ Fintype.card P) {n : ℕ} (hn : 0 < n) :
    value G n (fun _ : P => (0 : ℝ)) ≤ G * Real.sqrt ((n : ℝ) * Real.log (Fintype.card P) / 2) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set L := Real.log (Fintype.card P : ℝ) with hL
  have L0 : 0 < L := by
    rw [hL]
    exact Real.log_pos (by exact_mod_cast hP)
  set r := Real.sqrt ((n : ℝ) * L / 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r * r = (n : ℝ) * L / 2 := Real.mul_self_sqrt (by positivity)
  set lam := 4 * r / ((n : ℝ) * G) with hlam
  have hl : 0 < lam := by rw [hlam]; positivity
  have h := value_le_log_potential (G := G) (lam := lam) hG.le hl n (fun _ : P => (0 : ℝ))
  have hpot : potential lam (fun _ : P => (0 : ℝ)) = (Fintype.card P : ℝ) := by
    simp [potential]
  rw [hpot, ← hL] at h
  have h2 : (L + (n : ℝ) * (lam ^ 2 * G ^ 2 / 8)) / lam = G * r := by
    have e : L = 2 * (r * r) / (n : ℝ) := by rw [r2]; field_simp
    rw [e, hlam]
    field_simp
    ring
  rw [h2] at h
  exact h

/-- A structural evaluator returning both the action at the head of the record and
the shortfall state after that action.  Defining both together avoids a circular
policy/shortfall definition. -/
noncomputable def eval (G : ℝ) (n : ℕ) : List (Offer Bool P) → Bool × (P → ℝ)
  | [] => (false, fun _ => 0)
  | o :: l =>
      let D := (eval G n l).2
      let r := n - (o :: l).length
      let a := if value G r (move D o false) ≤ value G r (move D o true) then false else true
      (a, move D o a)

/-- The robot policy obtained by comparing the two continuation values. -/
noncomputable def valuePolicy (G : ℝ) (n : ℕ) (l : List (Offer Bool P)) : Bool :=
  (eval G n l).1

/-- The shortfall state produced by `valuePolicy`. -/
noncomputable def valueState (G : ℝ) (n : ℕ) (l : List (Offer Bool P)) : P → ℝ :=
  (eval G n l).2

theorem valueState_cons (G : ℝ) (n : ℕ) (o : Offer Bool P) (l : List (Offer Bool P)) :
    valueState G n (o :: l) = move (valueState G n l) o (valuePolicy G n (o :: l)) := by
  rfl

theorem valuePolicy_cons (G : ℝ) (n : ℕ) (o : Offer Bool P) (l : List (Offer Bool P)) :
    valuePolicy G n (o :: l) =
      if value G (n - (o :: l).length) (move (valueState G n l) o false) ≤
        value G (n - (o :: l).length) (move (valueState G n l) o true) then
        false else true := by
  rfl

theorem valueState_eq_due_sub_got (G : ℝ) (n : ℕ) :
    ∀ (l : List (Offer Bool P)) (j : P),
      valueState G n l j = due l j - got (valuePolicy G n) l j := by
  intro l
  induction l with
  | nil =>
      intro j
      simp [valueState, eval, due, got]
  | cons o l ih =>
      intro j
      rw [valueState_cons]
      simp only [move, shiftMean, due, got]
      rw [ih]
      ring

/-- Along every valid record, the value-derived policy does not increase the
remaining-horizon value above the value at the original origin. -/
theorem value_state_le {G : ℝ} (hG : 0 ≤ G) {n : ℕ} :
    ∀ (l : List (Offer Bool P)), (∀ o ∈ l, o.Within G) → l.length ≤ n →
      value G (n - l.length) (valueState G n l) ≤ value G n (fun _ : P => (0 : ℝ)) := by
  intro l
  induction l with
  | nil =>
      intro _ _
      simp [valueState, eval]
  | cons o l ih =>
      intro hl hlen
      simp only [List.length_cons] at hlen
      have ho : o.Within G := hl o (List.mem_cons_self ..)
      have hl' : ∀ o' ∈ l, o'.Within G :=
        fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')
      have hlen' : l.length ≤ n := by
        omega
      have ih' := ih hl' hlen'
      let D := valueState G n l
      let r := n - (o :: l).length
      have hrs : n - l.length = r + 1 := by
        dsimp [r]
        omega
      have hmem : min (value G r (move D o false)) (value G r (move D o true)) ∈
          nextValues G (value G r) D := ⟨o, ho, rfl⟩
      have hle : min (value G r (move D o false)) (value G r (move D o true)) ≤
          value G (n - l.length) D := by
        rw [hrs]
        change min (value G r (move D o false)) (value G r (move D o true)) ≤
          sSup (nextValues G (value G r) D)
        exact le_csSup (nextValues_bddAbove hG r D) hmem
      have hchosen : value G r (valueState G n (o :: l)) ≤
          min (value G r (move D o false)) (value G r (move D o true)) := by
        rw [valueState_cons, valuePolicy_cons]
        dsimp [D, r]
        split_ifs with h
        · rw [min_eq_left h]
        · rw [min_eq_right (le_of_not_ge h)]
      exact hchosen.trans (hle.trans ih')

theorem lower_constant_eq (G : ℝ) (n : ℕ) :
    (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n =
      G / 4 * Real.sqrt ((n : ℝ) / 3) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsqrt : Real.sqrt ((n : ℝ) / 3) = Real.sqrt n / Real.sqrt 3 :=
    Real.sqrt_div hn 3
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [hsqrt]
  field_simp [h3pos.ne']

/-- The existing two-kind construction, with one division of the person type,
gives the sharp explicit constant for every record policy. -/
theorem policy_lower_bound (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool P) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := loss_blocks (P := P) (k := 1) (G := G)
    (x := G / 4 * Real.sqrt ((n : ℝ) / 3)) (m := n) (by simpa using hP)
    (two_kinds hG n) w
  refine ⟨l, hl, by simpa using hlen, j, ?_⟩
  rw [lower_constant_eq]
  simpa using hj

/-- The policy-dependent two-kind lower bound also bounds the minimax value below. -/
theorem lower_bound (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G) (n : ℕ) :
    (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n ≤
      value G n (fun _ : P => (0 : ℝ)) := by
  let w : List (Offer Bool P) → Bool := valuePolicy G n
  obtain ⟨l, hl, hlen, j, hj⟩ := policy_lower_bound hP hG w n
  have hreal := value_state_le (G := G) hG.le (n := n) l hl (by rw [hlen])
  rw [hlen] at hreal
  simp only [Nat.sub_self, value] at hreal
  have hj' : got (valuePolicy G n) l j ≤
      due l j - (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n := by
    simpa [w] using hj
  have hstate : (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n ≤ valueState G n l j := by
    rw [valueState_eq_due_sub_got]
    linarith
  exact hstate.trans ((le_terminal _ j).trans hreal)

/-- The many-person construction also transfers to the minimax value.  Unlike
`policy_lower_bound`, this lower bound grows with the base-two logarithm of the
number of persons. -/
theorem log_lower_bound (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G)
    {n : ℕ} (hn : Nat.log 2 (Fintype.card P) ≤ n) :
    G * Real.sqrt ((n : ℝ) * (Nat.log 2 (Fintype.card P) : ℝ)) / 10 ≤
      value G n (fun _ : P => (0 : ℝ)) := by
  let w : List (Offer Bool P) → Bool := valuePolicy G n
  obtain ⟨l, hl, hlen, j, hj⟩ := loss_many (P := P) hP hG w hn
  have hreal := value_state_le (G := G) hG.le (n := n) l hl hlen
  have hterm := terminal_le_value (G := G) hG.le (n - l.length) (valueState G n l)
  have hj' : got (valuePolicy G n) l j ≤ due l j -
      G * Real.sqrt ((n : ℝ) * (Nat.log 2 (Fintype.card P) : ℝ)) / 10 := by
    simpa [w] using hj
  have hstate : G * Real.sqrt ((n : ℝ) * (Nat.log 2 (Fintype.card P) : ℝ)) / 10 ≤
      valueState G n l j := by
    rw [valueState_eq_due_sub_got]
    linarith
  exact hstate.trans ((le_terminal _ j).trans (hterm.trans hreal))

/-- Explicit two-sided bounds for the finite-person finite-horizon value. -/
theorem value_two_sided (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G)
    {n : ℕ} (hn : 0 < n) :
    (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n ≤
        value G n (fun _ : P => (0 : ℝ)) ∧
      value G n (fun _ : P => (0 : ℝ)) ≤
        G * Real.sqrt ((n : ℝ) * Real.log (Fintype.card P) / 2) :=
  ⟨lower_bound hP hG n, value_sqrt hG hP hn⟩

/-- For horizons at least `log₂ |P|`, the value has matching square-root order.
The lower expression uses the base-two logarithm with factor `1/10`; the upper
expression uses the natural logarithm with factor `√(1/2)`. -/
theorem value_log_two_sided (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G)
    {n : ℕ} (hn : Nat.log 2 (Fintype.card P) ≤ n) :
    G * Real.sqrt ((n : ℝ) * (Nat.log 2 (Fintype.card P) : ℝ)) / 10 ≤
        value G n (fun _ : P => (0 : ℝ)) ∧
      value G n (fun _ : P => (0 : ℝ)) ≤
        G * Real.sqrt ((n : ℝ) * Real.log (Fintype.card P) / 2) := by
  have hlog : 0 < Nat.log 2 (Fintype.card P) := Nat.log_pos (by norm_num) hP
  have hnpos : 0 < n := hlog.trans_le hn
  exact ⟨log_lower_bound hP hG hn, value_sqrt hG hP hnpos⟩

/-- The explicit two-person lower constant and the logarithmic upper constant
specialized to three persons. -/
theorem three_person_two_sided {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n ≤
        value (P := Fin 3) G n (fun _ => 0) ∧
      value (P := Fin 3) G n (fun _ => 0) ≤
        G * Real.sqrt ((n : ℝ) * Real.log 3 / 2) := by
  simpa using (value_two_sided (P := Fin 3) (by norm_num) hG hn)

/-- The function-state move at `Bool` is the pair-state move under `vec`. -/
theorem vec_move (D : ℝ × ℝ) (o : Offer Bool Bool) (a : Bool) :
    TwoPersonValue.vec (TwoPersonValue.move D o a) =
      move (TwoPersonValue.vec D) o a := by
  funext j
  cases j <;> rfl

/-- The general function-state value at `Bool` is exactly the repository's
pair-state two-person value. -/
theorem value_eq_twoPerson (G : ℝ) (n : ℕ) (D : ℝ × ℝ) :
    value (P := Bool) G n (TwoPersonValue.vec D) = TwoPersonValue.value G n D := by
  induction n generalizing D with
  | zero =>
      change terminal (TwoPersonValue.vec D) = max D.1 D.2
      apply le_antisymm
      · apply terminal_le
        intro j
        cases j
        · exact le_max_right _ _
        · exact le_max_left _ _
      · apply max_le
        · exact le_terminal _ true
        · exact le_terminal _ false
  | succ n ih =>
      change sSup (nextValues G (value G n) (TwoPersonValue.vec D)) =
        sSup (TwoPersonValue.nextValues G (TwoPersonValue.value G n) D)
      apply congrArg sSup
      ext x
      constructor
      · rintro ⟨o, ho, rfl⟩
        refine ⟨o, ho, ?_⟩
        rw [← vec_move, ← vec_move, ih, ih]
      · rintro ⟨o, ho, rfl⟩
        refine ⟨o, ho, ?_⟩
        rw [← ih, ← ih, vec_move, vec_move]

/-- The two-kind lower bound now applies to the original pair-state minimax
value as well as to record policies. -/
theorem twoPersonValue_lower_bound {G : ℝ} (hG : 0 < G) (n : ℕ) :
    (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n ≤
      TwoPersonValue.value G n (0, 0) := by
  have h := lower_bound (P := Bool) (by norm_num) hG n
  have heq := value_eq_twoPerson G n (0, 0)
  rw [← heq]
  have hvec : TwoPersonValue.vec (0, 0) = (fun _ : Bool => (0 : ℝ)) := by
    funext j
    cases j <;> rfl
  rw [hvec]
  exact h

end SafeAgents.Ledger.ManyPersonValue

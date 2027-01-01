import Trial.Rules.LedgerManyPersonValue

set_option linter.unusedSectionVars false

/-!
# Comparing finite-horizon values under a surjection of person types

If every person in a quotient type has at least one representative in a larger
type, every offer for the quotient game lifts to the larger game by copying
gains along the surjection.  The larger game is therefore at least as valuable
to the adversary.  In particular, adding principals cannot decrease the origin
value.  The one-step value is exactly `G / 2` for every nonempty finite person
type with at least two elements.
-/

namespace SafeAgents.Ledger.ManyPersonComparison

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.ManyPersonValue

variable {P Q : Type} [Fintype P] [Fintype Q]

/-- Copy an offer along a map of person types. -/
def pullbackOffer (f : P → Q) (o : Offer Bool Q) : Offer Bool P where
  lot := o.lot
  gain a j := o.gain a (f j)

/-- Copy a shortfall state along a map of person types. -/
def liftState (f : P → Q) (D : Q → ℝ) : P → ℝ :=
  fun j => D (f j)

theorem pullbackOffer_within {G : ℝ} {f : P → Q} {o : Offer Bool Q}
    (ho : o.Within G) : (pullbackOffer f o).Within G :=
  ⟨ho.law, fun a j => ho.nonneg a (f j), fun a j => ho.le a (f j)⟩

theorem mean_pullbackOffer (f : P → Q) (o : Offer Bool Q) (j : P) :
    (pullbackOffer f o).mean j = o.mean (f j) := by
  rfl

theorem shiftMean_pullbackOffer (f : P → Q) (o : Offer Bool Q) (a : Bool) (j : P) :
    shiftMean (pullbackOffer f o) a j = shiftMean o a (f j) := by
  rfl

theorem move_pullbackOffer (f : P → Q) (D : Q → ℝ) (o : Offer Bool Q) (a : Bool) :
    move (liftState f D) (pullbackOffer f o) a = liftState f (move D o a) := by
  funext j
  simp only [move, liftState, shiftMean_pullbackOffer]

/-- Surjectivity is exactly what makes copying a state preserve its largest coordinate. -/
theorem terminal_liftState [Nonempty P] [Nonempty Q] (f : P → Q)
    (hf : Function.Surjective f) (D : Q → ℝ) :
    terminal (liftState f D) = terminal D := by
  apply le_antisymm
  · apply terminal_le
    intro j
    exact le_terminal D (f j)
  · apply terminal_le
    intro q
    obtain ⟨j, rfl⟩ := hf q
    exact le_terminal (liftState f D) j

/-- A quotient game embeds into every larger game covering it. -/
theorem value_le_value_lift_of_surjective [Nonempty P] [Nonempty Q]
    {G : ℝ} (hG : 0 ≤ G) (f : P → Q) (hf : Function.Surjective f) :
    ∀ (n : ℕ) (D : Q → ℝ),
      value (P := Q) G n D ≤ value (P := P) G n (liftState f D) := by
  intro n
  induction n with
  | zero =>
      intro D
      change terminal D ≤ terminal (liftState f D)
      rw [terminal_liftState f hf]
  | succ n ih =>
      intro D
      change sSup (nextValues G (value (P := Q) G n) D) ≤
        sSup (nextValues G (value (P := P) G n) (liftState f D))
      apply csSup_le (nextValues_nonempty hG _ _)
      rintro x ⟨o, ho, rfl⟩
      have hfalse := ih (move D o false)
      have htrue := ih (move D o true)
      rw [← move_pullbackOffer f D o false] at hfalse
      rw [← move_pullbackOffer f D o true] at htrue
      have hmem : min
          (value (P := P) G n (move (liftState f D) (pullbackOffer f o) false))
          (value (P := P) G n (move (liftState f D) (pullbackOffer f o) true)) ∈
          nextValues G (value (P := P) G n) (liftState f D) :=
        ⟨pullbackOffer f o, pullbackOffer_within ho, rfl⟩
      exact (min_le_min hfalse htrue).trans
        (le_csSup (nextValues_bddAbove hG n _) hmem)

theorem value_origin_le_of_surjective [Nonempty P] [Nonempty Q]
    {G : ℝ} (hG : 0 ≤ G) (f : P → Q) (hf : Function.Surjective f) (n : ℕ) :
    value (P := Q) G n (fun _ => 0) ≤ value (P := P) G n (fun _ => 0) := by
  have h := value_le_value_lift_of_surjective hG f hf n (fun _ : Q => 0)
  have hzero : liftState f (fun _ : Q => 0) = (fun _ : P => 0) := by
    funext j
    rfl
  rwa [hzero] at h

/-- The same comparison after normalizing by `G * sqrt n`. -/
theorem value_div_mul_sqrt_le_of_surjective [Nonempty P] [Nonempty Q]
    {G : ℝ} (hG : 0 ≤ G) (f : P → Q) (hf : Function.Surjective f) (n : ℕ) :
    value (P := Q) G n (fun _ => 0) / (G * Real.sqrt n) ≤
      value (P := P) G n (fun _ => 0) / (G * Real.sqrt n) :=
  div_le_div_of_nonneg_right (value_origin_le_of_surjective hG f hf n)
    (mul_nonneg hG (Real.sqrt_nonneg _))

/-- Every finite type with at least two persons covers the two-person game. -/
theorem value_bool_le_of_card {P : Type} [Fintype P] [Nonempty P]
    (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    value (P := Bool) G n (fun _ => 0) ≤ value (P := P) G n (fun _ => 0) := by
  have hc : Fintype.card Bool ≤ Fintype.card P := by simpa using hP
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : P → Bool := Function.invFun e
  have hf : Function.Surjective f := by
    intro b
    refine ⟨e b, ?_⟩
    exact Function.leftInverse_invFun e.injective b
  exact value_origin_le_of_surjective hG f hf n

/-- Adding principals cannot decrease the repository's pair-state two-person value. -/
theorem twoPersonValue_le_value {P : Type} [Fintype P] [Nonempty P]
    (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    TwoPersonValue.value G n (0, 0) ≤ value (P := P) G n (fun _ => 0) := by
  rw [← ManyPersonValue.value_eq_twoPerson G n (0, 0)]
  have hvec : TwoPersonValue.vec (0, 0) = (fun _ : Bool => (0 : ℝ)) := by
    funext j
    cases j <;> rfl
  rw [hvec]
  exact value_bool_le_of_card hP hG n

theorem twoPersonValue_div_mul_sqrt_le {P : Type} [Fintype P] [Nonempty P]
    (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    TwoPersonValue.value G n (0, 0) / (G * Real.sqrt n) ≤
      value (P := P) G n (fun _ => 0) / (G * Real.sqrt n) :=
  div_le_div_of_nonneg_right (twoPersonValue_le_value hP hG n)
    (mul_nonneg hG (Real.sqrt_nonneg _))

/-- For action `false`, only the other action's lot probability multiplies the gain gap. -/
theorem shiftMean_false_le {P : Type} [Fintype P] {G : ℝ} {o : Offer Bool P}
    (ho : o.Within G) (j : P) : shiftMean o false j ≤ o.lot true * G := by
  have hsum : o.lot true + o.lot false = 1 := by
    simpa [Fintype.sum_bool] using ho.law.2
  have hpf : o.lot false = 1 - o.lot true := by linarith
  have heq : shiftMean o false j =
      o.lot true * (o.gain true j - o.gain false j) := by
    simp only [shiftMean, Offer.mean, Fintype.sum_bool]
    rw [hpf]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (ho.law.1 true)
  linarith [ho.le true j, ho.nonneg false j]

/-- For action `true`, only the other action's lot probability multiplies the gain gap. -/
theorem shiftMean_true_le {P : Type} [Fintype P] {G : ℝ} {o : Offer Bool P}
    (ho : o.Within G) (j : P) : shiftMean o true j ≤ o.lot false * G := by
  have hsum : o.lot true + o.lot false = 1 := by
    simpa [Fintype.sum_bool] using ho.law.2
  have hpt : o.lot true = 1 - o.lot false := by linarith
  have heq : shiftMean o true j =
      o.lot false * (o.gain false j - o.gain true j) := by
    simp only [shiftMean, Offer.mean, Fintype.sum_bool]
    rw [hpt]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (ho.law.1 false)
  linarith [ho.le false j, ho.nonneg true j]

theorem terminal_move_zero_false_le {P : Type} [Fintype P] [Nonempty P]
    {G : ℝ} {o : Offer Bool P} (ho : o.Within G) :
    terminal (move (fun _ : P => 0) o false) ≤ o.lot true * G := by
  apply terminal_le
  intro j
  simpa only [move, zero_add] using shiftMean_false_le ho j

theorem terminal_move_zero_true_le {P : Type} [Fintype P] [Nonempty P]
    {G : ℝ} {o : Offer Bool P} (ho : o.Within G) :
    terminal (move (fun _ : P => 0) o true) ≤ o.lot false * G := by
  apply terminal_le
  intro j
  simpa only [move, zero_add] using shiftMean_true_le ho j

/-- Whatever the number of persons, some action has one-step loss at most `G / 2`. -/
theorem min_terminal_move_zero_le_half {P : Type} [Fintype P] [Nonempty P]
    {G : ℝ} {o : Offer Bool P} (ho : o.Within G) :
    min (terminal (move (fun _ : P => 0) o false))
      (terminal (move (fun _ : P => 0) o true)) ≤ G / 2 := by
  have hG : 0 ≤ G :=
    (ho.nonneg false (Classical.arbitrary P)).trans (ho.le false (Classical.arbitrary P))
  have hsum : o.lot true + o.lot false = 1 := by
    simpa [Fintype.sum_bool] using ho.law.2
  have hminlot : min (o.lot true) (o.lot false) ≤ 1 / 2 := by
    rcases le_total (o.lot true) (o.lot false) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hmul : min (o.lot true * G) (o.lot false * G) =
      min (o.lot true) (o.lot false) * G := by
    rcases le_total (o.lot true) (o.lot false) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hG)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hG)]
  calc
    min (terminal (move (fun _ : P => 0) o false))
        (terminal (move (fun _ : P => 0) o true)) ≤
        min (o.lot true * G) (o.lot false * G) :=
      min_le_min (terminal_move_zero_false_le ho) (terminal_move_zero_true_le ho)
    _ = min (o.lot true) (o.lot false) * G := hmul
    _ ≤ (1 / 2) * G := mul_le_mul_of_nonneg_right hminlot hG
    _ = G / 2 := by ring

theorem value_one_origin_le_half {P : Type} [Fintype P] [Nonempty P]
    {G : ℝ} (hG : 0 ≤ G) : value (P := P) G 1 (fun _ => 0) ≤ G / 2 := by
  change sSup (nextValues G (value (P := P) G 0) (fun _ => 0)) ≤ G / 2
  apply csSup_le (nextValues_nonempty hG _ _)
  rintro x ⟨o, ho, rfl⟩
  change min (terminal (move (fun _ : P => 0) o false))
    (terminal (move (fun _ : P => 0) o true)) ≤ G / 2
  exact min_terminal_move_zero_le_half ho

/-- The exact one-step origin value is independent of the number of persons, provided there are two. -/
theorem value_one_origin_of_two_le_card {P : Type} [Fintype P] [Nonempty P]
    (hP : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 ≤ G) :
    value (P := P) G 1 (fun _ => 0) = G / 2 := by
  apply le_antisymm (value_one_origin_le_half hG)
  have h := twoPersonValue_le_value (P := P) hP hG 1
  rwa [TwoPersonValue.value_one_origin hG] at h

/-- With at most one person, the robot can prevent the shortfall from increasing. -/
theorem value_le_terminal_of_subsingleton {P : Type} [Fintype P] [Nonempty P]
    [Subsingleton P] {G : ℝ} (hG : 0 ≤ G) :
    ∀ (n : ℕ) (D : P → ℝ), value (P := P) G n D ≤ terminal D := by
  intro n
  induction n with
  | zero =>
      intro D
      exact le_rfl
  | succ n ih =>
      intro D
      change sSup (nextValues G (value (P := P) G n) D) ≤ terminal D
      apply csSup_le (nextValues_nonempty hG _ _)
      rintro x ⟨o, ho, rfl⟩
      let j₀ : P := Classical.arbitrary P
      obtain ⟨a, ha⟩ := exists_avg_le (p := o.lot) (x := fun a => o.gain a j₀) ho.law
      change o.mean j₀ ≤ o.gain a j₀ at ha
      have hshift : shiftMean o a j₀ ≤ 0 := by
        simp only [shiftMean]
        exact sub_nonpos.mpr ha
      have hmove : terminal (move D o a) ≤ terminal D := by
        apply terminal_le
        intro j
        have hj : j = j₀ := Subsingleton.elim _ _
        subst j
        have hjD := le_terminal D j₀
        simp only [move]
        linarith
      have hvalue := (ih (move D o a)).trans hmove
      cases a with
      | false => exact (min_le_left _ _).trans hvalue
      | true => exact (min_le_right _ _).trans hvalue

/-- The one-person game has no adversarial gain: its value is just the current shortfall. -/
theorem value_eq_terminal_of_subsingleton {P : Type} [Fintype P] [Nonempty P]
    [Subsingleton P] {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : P → ℝ) :
    value (P := P) G n D = terminal D :=
  le_antisymm (value_le_terminal_of_subsingleton hG n D) (terminal_le_value hG n D)

theorem value_origin_eq_zero_of_subsingleton {P : Type} [Fintype P] [Nonempty P]
    [Subsingleton P] {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    value (P := P) G n (fun _ => 0) = 0 := by
  rw [value_eq_terminal_of_subsingleton hG n]
  apply le_antisymm
  · apply terminal_le
    intro j
    rfl
  · simpa using le_terminal (fun _ : P => (0 : ℝ)) (Classical.arbitrary P)

end SafeAgents.Ledger.ManyPersonComparison

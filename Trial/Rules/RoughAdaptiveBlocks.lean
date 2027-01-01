import Trial.Rules.RoughHistoryErrors
import Trial.Rules.RoughCommonShock

/-!
# Adaptively sized blocks of history-dependent errors

A transition draws one error for a whole block.  The list `d past x` contains the
part discrepancies produced by that error; its length and entries may depend on
the whole preceding history `past`.  Only the total discrepancy of a new block
is assumed to have conditional mean zero.  Parts within a block may therefore
be perfectly correlated, while distinct blocks still have the martingale cross
term cancellation of `HistoryErrors`.

The main estimate keeps the block lengths instead of replacing every length by
`B`.  It bounds the mean square after `m` blocks by `B * c²` times the expected
number of parts.  If that number is exactly `n`, the bound is `n * B * c²`.
-/

namespace SafeAgents.Events.AdaptiveHistory

open SafeAgents SafeAgents.Events.HistoryErrors

variable {α : Type}

/-- The total discrepancy in one block.  All entries are generated from the
same drawn block error `x` and the preceding block history `past`. -/
def blockTotal (d : List α → α → List ℝ) (past : List α) (x : α) : ℝ :=
  (d past x).sum

/-- The number of parts in one block. -/
def blockLength (d : List α → α → List ℝ) (past : List α) (x : α) : ℕ :=
  (d past x).length

/-- The accumulated discrepancy over a history of blocks, latest block first. -/
def blockAccumulated (d : List α → α → List ℝ) : List α → ℝ
  | [] => 0
  | x :: past => blockAccumulated d past + blockTotal d past x

/-- The accumulated number of parts over a history of blocks. -/
def blockPartCount (d : List α → α → List ℝ) : List α → ℕ
  | [] => 0
  | x :: past => blockPartCount d past + blockLength d past x

/-- Block errors with conditionally centred block totals.  The next block law,
its size and its part discrepancies may all depend on the entire past.  Every
part discrepancy is bounded by `c`, and every possible block has at most `B`
parts.  No independence or centring of individual parts within a block is
assumed. -/
structure BlockErrors (k : List α → Meas ℝ α) (d : List α → α → List ℝ)
    (B : ℕ) (c : ℝ) : Prop where
  /-- Every history has a probability law for its next block error. -/
  prob : ∀ past, Meas.IsProb (k past)
  /-- The total discrepancy of the next block has conditional mean zero. -/
  mean : ∀ past, Meas.expect (k past) (blockTotal d past) = 0
  /-- Every possible part discrepancy has absolute value at most `c`. -/
  bound : ∀ past x, x ∈ (k past).support → ∀ r ∈ d past x, |r| ≤ c
  /-- Every possible next block has at most `B` parts. -/
  size : ∀ past x, x ∈ (k past).support → blockLength d past x ≤ B

variable {k : List α → Meas ℝ α} {d : List α → α → List ℝ} {B : ℕ} {c : ℝ}

namespace BlockErrors

/-- Every finite block-history law is a probability law. -/
theorem historyLaw_isProb (h : BlockErrors k d B c) (m : ℕ) :
    Meas.IsProb (historyLaw k m) := by
  induction m with
  | zero => exact Meas.isProb_pure []
  | succ m ih =>
      rw [historyLaw]
      exact ih.bind fun past _ => (h.prob past).map _

@[simp] theorem blockAccumulated_cons (x : α) (past : List α) :
    blockAccumulated d (x :: past) = blockAccumulated d past + blockTotal d past x := rfl

@[simp] theorem blockPartCount_cons (x : α) (past : List α) :
    blockPartCount d (x :: past) = blockPartCount d past + blockLength d past x := rfl

/-- The accumulated block discrepancy is centred. -/
theorem mean_blockAccumulated (h : BlockErrors k d B c) (m : ℕ) :
    Meas.expect (historyLaw k m) (blockAccumulated d) = 0 := by
  induction m with
  | zero => simp [historyLaw, blockAccumulated]
  | succ m ih =>
      rw [expect_historyLaw_succ]
      have hstep : ∀ past ∈ (historyLaw k m).support,
          Meas.expect (k past) (fun x => blockAccumulated d (x :: past)) =
            blockAccumulated d past := by
        intro past _
        simp only [blockAccumulated_cons]
        rw [Meas.expect_add_fun, compound_expect_const, (h.prob past).2, h.mean past]
        ring
      rw [Meas.expect_congr hstep]
      exact ih

/-- Conditional centring of a block total removes the cross term when that
block is prepended to a history. -/
theorem expect_square_blockCons (h : BlockErrors k d B c) (past : List α) :
    Meas.expect (k past) (fun x => (blockAccumulated d (x :: past)) ^ 2) =
      (blockAccumulated d past) ^ 2 +
        Meas.expect (k past) (fun x => (blockTotal d past x) ^ 2) := by
  have hfun : (fun x => (blockAccumulated d (x :: past)) ^ 2) =
      (fun x => (blockAccumulated d past) ^ 2 +
        (2 * blockAccumulated d past) * blockTotal d past x +
        (blockTotal d past x) ^ 2) := by
    funext x
    simp only [blockAccumulated_cons]
    ring
  rw [hfun, Meas.expect_add_fun, Meas.expect_add_fun, expect_mul_left,
    compound_expect_const, (h.prob past).2, h.mean past]
  ring

/-- The absolute value of a list sum is at most its length times a common
absolute bound on its entries. -/
theorem abs_sum_le_length_mul {xs : List ℝ} {c : ℝ}
    (h : ∀ r ∈ xs, |r| ≤ c) : |xs.sum| ≤ (xs.length : ℝ) * c := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
      have hr : |r| ≤ c := h r (by simp)
      have htail : ∀ s ∈ xs, |s| ≤ c := by
        intro s hs
        exact h s (by simp [hs])
      have hc : 0 ≤ c := (abs_nonneg r).trans hr
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        |r + xs.sum| ≤ |r| + |xs.sum| := abs_add_le _ _
        _ ≤ c + (xs.length : ℝ) * c := add_le_add hr (ih htail)
        _ = ((xs.length : ℝ) + 1) * c := by ring

/-- One block contributes at most `B * c²` per part to the second moment.
This is the point where perfect correlation inside a block is paid for. -/
theorem blockTotal_sq_le (h : BlockErrors k d B c) {past : List α} {x : α}
    (hx : x ∈ (k past).support) :
    (blockTotal d past x) ^ 2 ≤
      (B : ℝ) * c ^ 2 * (blockLength d past x : ℝ) := by
  have habs : |blockTotal d past x| ≤ (blockLength d past x : ℝ) * c := by
    exact abs_sum_le_length_mul (h.bound past x hx)
  have hlen : (blockLength d past x : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast h.size past x hx
  have hlen0 : 0 ≤ (blockLength d past x : ℝ) := by positivity
  have hsq : (blockTotal d past x) ^ 2 ≤
      ((blockLength d past x : ℝ) * c) ^ 2 :=
    sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
  calc
    (blockTotal d past x) ^ 2 ≤ ((blockLength d past x : ℝ) * c) ^ 2 := hsq
    _ = (blockLength d past x : ℝ) ^ 2 * c ^ 2 := by ring
    _ ≤ ((B : ℝ) * (blockLength d past x : ℝ)) * c ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
      nlinarith
    _ = (B : ℝ) * c ^ 2 * (blockLength d past x : ℝ) := by ring

/-- The conditional expected square of one block total is bounded by `B * c²`
times its conditional expected length. -/
theorem expect_blockTotal_sq_le (h : BlockErrors k d B c) (past : List α) :
    Meas.expect (k past) (fun x => (blockTotal d past x) ^ 2) ≤
      (B : ℝ) * c ^ 2 *
        Meas.expect (k past) (fun x => (blockLength d past x : ℝ)) := by
  calc
    Meas.expect (k past) (fun x => (blockTotal d past x) ^ 2) ≤
        Meas.expect (k past) (fun x =>
          (B : ℝ) * c ^ 2 * (blockLength d past x : ℝ)) := by
      apply Meas.expect_mono (h.prob past).1
      intro x hx
      exact blockTotal_sq_le h hx
    _ = (B : ℝ) * c ^ 2 *
        Meas.expect (k past) (fun x => (blockLength d past x : ℝ)) := by
      rw [expect_mul_left]

/-- One-step recursion for the expected number of parts. -/
theorem expect_blockPartCount_succ (h : BlockErrors k d B c) (m : ℕ) :
    Meas.expect (historyLaw k (m + 1)) (fun past => (blockPartCount d past : ℝ)) =
      Meas.expect (historyLaw k m) (fun past => (blockPartCount d past : ℝ)) +
        Meas.expect (historyLaw k m) (fun past =>
          Meas.expect (k past) (fun x => (blockLength d past x : ℝ))) := by
  rw [expect_historyLaw_succ]
  have hstep : ∀ past ∈ (historyLaw k m).support,
      Meas.expect (k past) (fun x => (blockPartCount d (x :: past) : ℝ)) =
        (blockPartCount d past : ℝ) +
          Meas.expect (k past) (fun x => (blockLength d past x : ℝ)) := by
    intro past _
    simp only [blockPartCount_cons, Nat.cast_add]
    rw [Meas.expect_add_fun, compound_expect_const, (h.prob past).2, mul_one]
  rw [Meas.expect_congr hstep, Meas.expect_add_fun]

/-- **Adaptive block mean-square bound.**  After `m` blocks, the expected
square of the accumulated discrepancy is at most `B * c²` times the expected
total number of parts.  Block sizes and laws may depend on the whole past. -/
theorem square_blockAccumulated (h : BlockErrors k d B c) (m : ℕ) :
    Meas.expect (historyLaw k m) (fun past => (blockAccumulated d past) ^ 2) ≤
      (B : ℝ) * c ^ 2 *
        Meas.expect (historyLaw k m) (fun past => (blockPartCount d past : ℝ)) := by
  induction m with
  | zero => simp [historyLaw, blockAccumulated, blockPartCount]
  | succ m ih =>
      calc
        Meas.expect (historyLaw k (m + 1)) (fun past => (blockAccumulated d past) ^ 2) =
            Meas.expect (historyLaw k m) (fun past =>
              Meas.expect (k past) (fun x => (blockAccumulated d (x :: past)) ^ 2)) :=
          expect_historyLaw_succ m _
        _ ≤ Meas.expect (historyLaw k m) (fun past =>
            (blockAccumulated d past) ^ 2 + (B : ℝ) * c ^ 2 *
              Meas.expect (k past) (fun x => (blockLength d past x : ℝ))) := by
          apply Meas.expect_mono (historyLaw_isProb h m).1
          intro past _
          rw [expect_square_blockCons h past]
          exact add_le_add (le_refl _) (expect_blockTotal_sq_le h past)
        _ = Meas.expect (historyLaw k m) (fun past => (blockAccumulated d past) ^ 2) +
            (B : ℝ) * c ^ 2 * Meas.expect (historyLaw k m) (fun past =>
              Meas.expect (k past) (fun x => (blockLength d past x : ℝ))) := by
          rw [Meas.expect_add_fun, expect_mul_left]
        _ = Meas.expect (historyLaw k m) (fun past => (blockAccumulated d past) ^ 2) +
            (B : ℝ) * c ^ 2 *
              (Meas.expect (historyLaw k (m + 1))
                  (fun past => (blockPartCount d past : ℝ)) -
                Meas.expect (historyLaw k m)
                  (fun past => (blockPartCount d past : ℝ))) := by
          rw [expect_blockPartCount_succ h m]
          ring
        _ ≤ (B : ℝ) * c ^ 2 *
              Meas.expect (historyLaw k m) (fun past => (blockPartCount d past : ℝ)) +
            (B : ℝ) * c ^ 2 *
              (Meas.expect (historyLaw k (m + 1))
                  (fun past => (blockPartCount d past : ℝ)) -
                Meas.expect (historyLaw k m)
                  (fun past => (blockPartCount d past : ℝ))) := by
          exact add_le_add ih (le_refl _)
        _ = (B : ℝ) * c ^ 2 *
            Meas.expect (historyLaw k (m + 1))
              (fun past => (blockPartCount d past : ℝ)) := by ring

/-- **Exact second moment for constant conditional block variance.**  If every
conditional block total has second moment `s`, all cross terms vanish and the
accumulated second moment after `m` blocks is exactly `m * s`. -/
theorem square_blockAccumulated_eq_of_second (h : BlockErrors k d B c) {s : ℝ}
    (hsecond : ∀ past, Meas.expect (k past) (fun x => (blockTotal d past x) ^ 2) = s)
    (m : ℕ) :
    Meas.expect (historyLaw k m) (fun past => (blockAccumulated d past) ^ 2) =
      (m : ℝ) * s := by
  induction m with
  | zero => simp [historyLaw, blockAccumulated]
  | succ m ih =>
      rw [expect_historyLaw_succ]
      have hstep : ∀ past ∈ (historyLaw k m).support,
          Meas.expect (k past) (fun x => (blockAccumulated d (x :: past)) ^ 2) =
            (blockAccumulated d past) ^ 2 + s := by
        intro past _
        rw [expect_square_blockCons h past, hsecond past]
      rw [Meas.expect_congr hstep, Meas.expect_add_fun, compound_expect_const,
        (historyLaw_isProb h m).2, mul_one, ih]
      push_cast
      ring

/-- The expected part count is `n` when every possible final history has `n`
parts. -/
theorem expect_blockPartCount_eq (h : BlockErrors k d B c) (m : ℕ) {n : ℕ}
    (hcount : ∀ past ∈ (historyLaw k m).support, blockPartCount d past = n) :
    Meas.expect (historyLaw k m) (fun past => (blockPartCount d past : ℝ)) = (n : ℝ) := by
  calc
    _ = Meas.expect (historyLaw k m) (fun _ => (n : ℝ)) := by
      apply Meas.expect_congr
      intro past hpast
      rw [hcount past hpast]
    _ = (n : ℝ) := by rw [compound_expect_const, (historyLaw_isProb h m).2, mul_one]

/-- **Fixed-size whole-play corollary.**  If every possible history after `m`
blocks contains exactly `n` parts, the mean square is at most `n * B * c²`. -/
theorem square_blockAccumulated_of_partCount (h : BlockErrors k d B c) (m : ℕ) {n : ℕ}
    (hcount : ∀ past ∈ (historyLaw k m).support, blockPartCount d past = n) :
    Meas.expect (historyLaw k m) (fun past => (blockAccumulated d past) ^ 2) ≤
      (n : ℝ) * (B : ℝ) * c ^ 2 := by
  have hsquare := square_blockAccumulated h m
  rw [expect_blockPartCount_eq h m hcount] at hsquare
  calc
    _ ≤ (B : ℝ) * c ^ 2 * (n : ℝ) := hsquare
    _ = (n : ℝ) * (B : ℝ) * c ^ 2 := by ring

/-- **A large accumulated block discrepancy is rare.**  The numerator is
`B * c²` times the expected number of parts, so uneven and history-dependent
block sizes are accounted for without replacing every block by a worst-case
block of size `B`. -/
theorem rare_blockAccumulated (h : BlockErrors k d B c) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Meas.expect (historyLaw k m)
        (fun past => if a ≤ blockAccumulated d past then 1 else 0) ≤
      ((B : ℝ) * c ^ 2 *
        Meas.expect (historyLaw k m) (fun past => (blockPartCount d past : ℝ))) / a ^ 2 := by
  have hsquare := square_blockAccumulated h m
  have hpoint : ∀ past ∈ (historyLaw k m).support,
      (if a ≤ blockAccumulated d past then (1 : ℝ) else 0) ≤
        (a ^ 2)⁻¹ * (blockAccumulated d past) ^ 2 := by
    intro past _
    split_ifs with hpast
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hpast 2
    · positivity
  have hmon := Meas.expect_mono (historyLaw_isProb h m).1 hpoint
  rw [expect_mul_left] at hmon
  refine hmon.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

/-- **Fixed-size whole-play rare-event corollary.**  For exactly `n` parts and
positive excess `a`, the exceedance chance is at most `n * B * c² / a²`. -/
theorem rare_blockAccumulated_of_partCount (h : BlockErrors k d B c) (m : ℕ) {n : ℕ}
    (hcount : ∀ past ∈ (historyLaw k m).support, blockPartCount d past = n)
    {a : ℝ} (ha : 0 < a) :
    Meas.expect (historyLaw k m)
        (fun past => if a ≤ blockAccumulated d past then 1 else 0) ≤
      (n : ℝ) * (B : ℝ) * c ^ 2 / a ^ 2 := by
  have hrare := rare_blockAccumulated h ha m
  rw [expect_blockPartCount_eq h m hcount] at hrare
  calc
    _ ≤ ((B : ℝ) * c ^ 2 * (n : ℝ)) / a ^ 2 := hrare
    _ = (n : ℝ) * (B : ℝ) * c ^ 2 / a ^ 2 := by ring

end BlockErrors

/-- A history-dependent block size: the block after a latest `true` error has
one part, while every other block has two. -/
def adaptiveBlockSize (past : List Bool) : ℕ :=
  if past.head? = some true then 1 else 2

/-- One fair sign shared within a block whose size depends on the past. -/
def adaptiveSignBlock (past : List Bool) (b : Bool) : List ℝ :=
  List.replicate (adaptiveBlockSize past) (signedBool b)

@[simp] theorem adaptiveSignBlock_total (past : List Bool) (b : Bool) :
    blockTotal adaptiveSignBlock past b = (adaptiveBlockSize past : ℝ) * signedBool b := by
  simp [blockTotal, adaptiveSignBlock, List.sum_replicate, nsmul_eq_mul]

/-- The adaptive block size genuinely changes with the latest past error. -/
theorem adaptiveBlockSize_depends_on_history :
    adaptiveBlockSize [] = 2 ∧ adaptiveBlockSize [true] = 1 ∧ adaptiveBlockSize [false] = 2 := by
  norm_num [adaptiveBlockSize]

/-- History-dependent shared signs satisfy the block hypotheses with `B = 2`
and per-part bound `1`.  Only each block total is centred; its individual
parts are identical and hence need not be centred or independent. -/
theorem adaptiveSignBlock_errors :
    BlockErrors (fun _ : List Bool => fairBool) adaptiveSignBlock 2 1 where
  prob _ := fairBool_isProb
  mean past := by
    change Meas.expect fairBool (fun b => blockTotal adaptiveSignBlock past b) = 0
    simp only [adaptiveSignBlock_total]
    rw [expect_mul_left, fairBool_mean, mul_zero]
  bound past x _ r hr := by
    change r ∈ List.replicate (adaptiveBlockSize past) (signedBool x) at hr
    rcases List.mem_replicate.1 hr with ⟨_, rfl⟩
    cases x <;> norm_num [signedBool]
  size past x _ := by
    simp only [blockLength, adaptiveSignBlock, List.length_replicate]
    unfold adaptiveBlockSize
    split_ifs <;> omega

/-- One fair sign shared by every part of a block of fixed size `B`.  This is
a nontrivial instance in which parts within a block are perfectly correlated
and distinct blocks are independent fair draws. -/
def repeatedSignBlock (B : ℕ) (_ : List Bool) (b : Bool) : List ℝ :=
  List.replicate B (signedBool b)

@[simp] theorem repeatedSignBlock_total (B : ℕ) (past : List Bool) (b : Bool) :
    blockTotal (repeatedSignBlock B) past b = (B : ℝ) * signedBool b := by
  simp [blockTotal, repeatedSignBlock, List.sum_replicate, nsmul_eq_mul]

/-- Repeated fair signs satisfy the adaptive block hypotheses with per-part
bound `1` and block-size bound `B`. -/
theorem repeatedSignBlock_errors (B : ℕ) :
    BlockErrors (fun _ : List Bool => fairBool) (repeatedSignBlock B) B 1 where
  prob _ := fairBool_isProb
  mean past := by
    change Meas.expect fairBool (fun b => blockTotal (repeatedSignBlock B) past b) = 0
    simp only [repeatedSignBlock_total]
    rw [expect_mul_left, fairBool_mean, mul_zero]
  bound past x _ r hr := by
    change r ∈ List.replicate B (signedBool x) at hr
    rcases List.mem_replicate.1 hr with ⟨_, rfl⟩
    cases x <;> norm_num [signedBool]
  size past x _ := by
    simp [blockLength, repeatedSignBlock]

/-- A block of `B` shared fair signs has conditional second moment `B²`. -/
theorem repeatedSignBlock_second (B : ℕ) (past : List Bool) :
    Meas.expect fairBool
        (fun b => (blockTotal (repeatedSignBlock B) past b) ^ 2) = (B : ℝ) ^ 2 := by
  simp only [repeatedSignBlock_total]
  have hfun : (fun b => ((B : ℝ) * signedBool b) ^ 2) =
      (fun b => (B : ℝ) ^ 2 * (signedBool b) ^ 2) := by
    funext b
    ring
  rw [hfun, expect_mul_left, fairBool_second, mul_one]

/-- **The block factor is sharp.**  After `m` independent blocks of `B` shared
fair signs, the exact mean square is `m * B²`.  Since there are `m * B` parts,
this equals the fixed-part upper bound `(m * B) * B * 1²`. -/
theorem repeatedSignBlock_square (B m : ℕ) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) m)
        (fun past => (blockAccumulated (repeatedSignBlock B) past) ^ 2) =
      (m : ℝ) * (B : ℝ) ^ 2 :=
  BlockErrors.square_blockAccumulated_eq_of_second (repeatedSignBlock_errors B)
    (repeatedSignBlock_second B) m

/-- The number of parts in a repeated-sign history is its number of blocks
times `B`. -/
theorem repeatedSignBlock_partCount (B : ℕ) (past : List Bool) :
    blockPartCount (repeatedSignBlock B) past = past.length * B := by
  induction past with
  | nil => simp [blockPartCount]
  | cons x past ih =>
      simp [blockLength, repeatedSignBlock, Nat.add_mul, ih]

/-- The expected part count after `m` repeated-sign blocks is `m * B`. -/
theorem repeatedSignBlock_expect_partCount (B m : ℕ) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) m)
        (fun past => (blockPartCount (repeatedSignBlock B) past : ℝ)) =
      (m : ℝ) * (B : ℝ) := by
  induction m with
  | zero => simp [historyLaw, blockPartCount]
  | succ m ih =>
      rw [BlockErrors.expect_blockPartCount_succ (repeatedSignBlock_errors B) m, ih]
      have hinner : ∀ past : List Bool,
          Meas.expect fairBool
            (fun x => (blockLength (repeatedSignBlock B) past x : ℝ)) = (B : ℝ) := by
        intro past
        simp only [blockLength, repeatedSignBlock, List.length_replicate]
        rw [compound_expect_const, fairBool_isProb.2, mul_one]
      have hstep : ∀ past ∈ (historyLaw (fun _ : List Bool => fairBool) m).support,
          Meas.expect fairBool
            (fun x => (blockLength (repeatedSignBlock B) past x : ℝ)) = (B : ℝ) :=
        fun past _ => hinner past
      rw [Meas.expect_congr hstep, compound_expect_const,
        (BlockErrors.historyLaw_isProb (repeatedSignBlock_errors B) m).2, mul_one]
      push_cast
      ring

/-- The general length-weighted mean-square bound is attained, not merely up
to a constant, by shared fair signs. -/
theorem repeatedSignBlock_square_attains_bound (B m : ℕ) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) m)
        (fun past => (blockAccumulated (repeatedSignBlock B) past) ^ 2) =
      (B : ℝ) * (1 : ℝ) ^ 2 *
        Meas.expect (historyLaw (fun _ : List Bool => fairBool) m)
          (fun past => (blockPartCount (repeatedSignBlock B) past : ℝ)) := by
  rw [repeatedSignBlock_square, repeatedSignBlock_expect_partCount]
  ring

/-- The policy type for the existing common-shock counterexample. -/
abbrev CommonShockPolicy :=
  SafeAgents.Sit Unit (SafeAgents.Pile.One SafeAgents.CommonShock.State) → Unit → ℝ

/-- The actual mixed mean square in `CommonShock`, packaged for comparison
with the bound obtained by pretending that its steps are independent. -/
noncomputable def commonShockMeanSquare (p : CommonShockPolicy) (n : ℕ) : ℝ :=
  1 / 2 * ((SafeAgents.CommonShock.world false).endMean SafeAgents.CommonShock.payoff p
      (SafeAgents.Pile.sit (SafeAgents.CommonShock.start n)) -
    SafeAgents.CommonShock.model.endMean SafeAgents.CommonShock.payoff p
      (SafeAgents.Pile.sit (SafeAgents.CommonShock.start n))) ^ 2 +
  1 / 2 * ((SafeAgents.CommonShock.world true).endMean SafeAgents.CommonShock.payoff p
      (SafeAgents.Pile.sit (SafeAgents.CommonShock.start n)) -
    SafeAgents.CommonShock.model.endMean SafeAgents.CommonShock.payoff p
      (SafeAgents.Pile.sit (SafeAgents.CommonShock.start n))) ^ 2

/-- **One-step mean-rightness and a uniform step bound are insufficient without
the block cross-moment hypothesis.**  `CommonShock.right_on_average` and
`CommonShock.step_discrepancy` prove those one-step properties with `c = 1/2`.
For every `n > 1`, their independent allowance `n * c²` is strictly below the
actual common-shock mean square. -/
theorem commonShock_oneStep_bound_too_small {p : CommonShockPolicy}
    (hp : ∀ s, p s () = 1) {n : ℕ} (hn : 1 < n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ 2 < commonShockMeanSquare p n := by
  unfold commonShockMeanSquare
  rw [SafeAgents.CommonShock.mean_square hp n]
  exact SafeAgents.CommonShock.independent_square_too_small hn

end SafeAgents.Events.AdaptiveHistory

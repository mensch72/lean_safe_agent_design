import Trial.Power.Axioms.TwoRatesAccountFinite

/-!
# Accounts on finite plays in finite graphs with cycles

Algebraic layer for `FinitePlay`: factor products, transfer functions, concatenation,
repetition of a cycle, and the affine formula for the transfer of a play.
-/

namespace SafeAgents.TwoRates.CycleAccount

open SafeAgents.TwoRates.FiniteHeightAccount

universe u

variable {σ : Type u}

/-- Product of the edge factors along a finite play. -/
noncomputable def playProd {step : σ → σ → Prop} (ρ : σ → σ → ℝ) {s t : σ}
    (p : FinitePlay step s t) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) 1
    (fun {t v} _ _ ih => ih * ρ t v)

@[simp] theorem playProd_start {step : σ → σ → Prop} (ρ : σ → σ → ℝ) (s : σ) :
    playProd ρ (FinitePlay.start (step := step) s) = 1 := rfl

@[simp] theorem playProd_extend {step : σ → σ → Prop} (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    playProd ρ (p.extend h) = playProd ρ p * ρ t v := rfl

/-- The affine transfer at a play: it applies the play's edge factors to an incoming
account `m`, adding the increments at all targets visited.  It is independent of the
source increment. -/
noncomputable def playTransfer {step : σ → σ → Prop} (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {s t : σ} (p : FinitePlay step s t) (m : ℝ) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) m
    (fun {t v} _ _ ih => u v + ρ t v * ih)

@[simp] theorem playTransfer_start {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (s : σ) (m : ℝ) :
    playTransfer u ρ (FinitePlay.start (step := step) s) m = m := rfl

@[simp] theorem playTransfer_extend {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t v : σ} (p : FinitePlay step s t)
    (h : step t v) (m : ℝ) :
    playTransfer u ρ (p.extend h) m = u v + ρ t v * playTransfer u ρ p m := rfl

/-- The account is the transfer applied to the source increment. -/
theorem account_eq_transfer {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) :
    p.account u ρ = playTransfer u ρ p (u s) := by
  induction p with
  | start => rfl
  | @extend t v p h ih => simp [ih]

/-- Concatenation of finite plays. -/
def playAppend {step : σ → σ → Prop} {s t : σ} (p : FinitePlay step s t) :
    {r : σ} → FinitePlay step t r → FinitePlay step s r
  | _, .start _ => p
  | _, .extend q h => (playAppend p q).extend h

@[simp] theorem playAppend_start {step : σ → σ → Prop} {s t : σ}
    (p : FinitePlay step s t) :
    playAppend p (FinitePlay.start (step := step) t) = p := rfl

@[simp] theorem playAppend_extend {step : σ → σ → Prop} {s t v r : σ}
    (p : FinitePlay step s t) (q : FinitePlay step t v) (h : step v r) :
    playAppend p (q.extend h) = (playAppend p q).extend h := rfl

@[simp] theorem length_playAppend {step : σ → σ → Prop} {s t r : σ}
    (p : FinitePlay step s t) (q : FinitePlay step t r) :
    (playAppend p q).length = p.length + q.length := by
  induction q with
  | start => simp
  | @extend v r q h ih => simp [ih, Nat.add_assoc]

@[simp] theorem playProd_playAppend {step : σ → σ → Prop} (ρ : σ → σ → ℝ)
    {s t r : σ} (p : FinitePlay step s t) (q : FinitePlay step t r) :
    playProd ρ (playAppend p q) = playProd ρ p * playProd ρ q := by
  induction q with
  | start => simp
  | @extend v r q h ih => simp [ih, mul_assoc]

/-- Transfer is a monoid action: concatenation corresponds to composition of transfers. -/
theorem playTransfer_playAppend {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t r : σ} (p : FinitePlay step s t)
    (q : FinitePlay step t r) (m : ℝ) :
    playTransfer u ρ (playAppend p q) m =
      playTransfer u ρ q (playTransfer u ρ p m) := by
  induction q with
  | start => rfl
  | @extend v r q h ih => simp [ih]

/-- The account of a concatenation: transfer the incoming account through the suffix. -/
theorem account_playAppend {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t r : σ} (p : FinitePlay step s t)
    (q : FinitePlay step t r) :
    (playAppend p q).account u ρ =
      playTransfer u ρ q (p.account u ρ) := by
  rw [account_eq_transfer, playTransfer_playAppend, ← account_eq_transfer]

/-- The constant term of the transfer, i.e. the transfer from incoming account `0`. -/
noncomputable def playOffset {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) : ℝ :=
  playTransfer u ρ p 0

@[simp] theorem playOffset_start {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (s : σ) :
    playOffset u ρ (FinitePlay.start (step := step) s) = 0 := rfl

@[simp] theorem playOffset_extend {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t v : σ} (p : FinitePlay step s t) (h : step t v) :
    playOffset u ρ (p.extend h) = u v + ρ t v * playOffset u ρ p := rfl

/-- Every transfer is affine, with slope equal to the product of its edge factors. -/
theorem playTransfer_eq_offset_add_mul {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) (m : ℝ) :
    playTransfer u ρ p m = playOffset u ρ p + playProd ρ p * m := by
  induction p with
  | start => simp [playOffset, playProd, playTransfer]
  | @extend t v p h ih =>
      simp only [playTransfer_extend, playOffset_extend, playProd_extend, ih]
      ring

/-- The account equals the offset plus the source increment weighted by the full product. -/
theorem account_eq_offset_add_prod {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) :
    p.account u ρ = playOffset u ρ p + playProd ρ p * u s := by
  rw [account_eq_transfer, playTransfer_eq_offset_add_mul]

/-- Account of a concatenation in terms of the suffix account, suffix product and the
difference of the prefix account from the suffix source increment. -/
theorem account_playAppend_eq {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {s t r : σ} (p : FinitePlay step s t)
    (q : FinitePlay step t r) :
    (playAppend p q).account u ρ =
      q.account u ρ + playProd ρ q * (p.account u ρ - u t) := by
  rw [account_playAppend, playTransfer_eq_offset_add_mul,
    account_eq_offset_add_prod u ρ q]
  ring

/-- Associativity of play concatenation. -/
theorem playAppend_assoc {step : σ → σ → Prop} {s t r w : σ}
    (p : FinitePlay step s t) (q : FinitePlay step t r)
    (r' : FinitePlay step r w) :
    playAppend (playAppend p q) r' = playAppend p (playAppend q r') := by
  induction r' with
  | start => simp
  | @extend v w r' h ih => simp [ih]


/-! ### Nonnegativity and monotonicity -/

theorem playProd_nonneg {step : σ → σ → Prop} (ρ : σ → σ → ℝ)
    (hρ : ∀ a b, 0 ≤ ρ a b) {s t : σ} (p : FinitePlay step s t) :
    0 ≤ playProd ρ p := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
      rw [playProd_extend]
      exact mul_nonneg ih (hρ t v)

theorem playOffset_nonneg {step : σ → σ → Prop} (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b) {s t : σ}
    (p : FinitePlay step s t) :
    0 ≤ playOffset u ρ p := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
      rw [playOffset_extend]
      exact add_nonneg (hu v) (mul_nonneg (hρ t v) ih)

theorem playTransfer_nonneg {step : σ → σ → Prop} (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b) {s t : σ}
    (p : FinitePlay step s t) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ playTransfer u ρ p m := by
  rw [playTransfer_eq_offset_add_mul]
  exact add_nonneg (playOffset_nonneg u ρ hu hρ p)
    (mul_nonneg (playProd_nonneg ρ hρ p) hm)

theorem playTransfer_mono {step : σ → σ → Prop} (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hρ : ∀ a b, 0 ≤ ρ a b) {s t : σ} (p : FinitePlay step s t)
    {m m' : ℝ} (hmm : m ≤ m') :
    playTransfer u ρ p m ≤ playTransfer u ρ p m' := by
  rw [playTransfer_eq_offset_add_mul, playTransfer_eq_offset_add_mul]
  exact add_le_add (le_refl (playOffset u ρ p))
    (mul_le_mul_of_nonneg_left hmm (playProd_nonneg ρ hρ p))

/-- A positive-length play ending at `v` has offset at least `u v`. -/
theorem le_playOffset_of_length_pos {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s t : σ} (p : FinitePlay step s t) (hlen : 0 < p.length) :
    u t ≤ playOffset u ρ p := by
  cases p with
  | start => simp at hlen
  | @extend a t p h =>
      rw [playOffset_extend]
      exact le_add_of_nonneg_right
        (mul_nonneg (hρ a t) (playOffset_nonneg u ρ hu hρ p))

/-- For a positive-length play with nonnegative data, a positive account forces a positive
offset.  This is the exact cycle-positivity hypothesis used for repetition. -/
theorem playOffset_pos_of_account_pos {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {v : σ} (p : FinitePlay step v v) (hlen : 0 < p.length)
    (hacc : 0 < p.account u ρ) : 0 < playOffset u ρ p := by
  have hoff_nonneg : 0 ≤ playOffset u ρ p := playOffset_nonneg u ρ hu hρ p
  have hle : u v ≤ playOffset u ρ p :=
    le_playOffset_of_length_pos u ρ hu hρ p hlen
  by_contra hpos
  have hoff_zero : playOffset u ρ p = 0 :=
    le_antisymm (le_of_not_gt hpos) hoff_nonneg
  have huv_zero : u v = 0 := le_antisymm (hoff_zero ▸ hle) (hu v)
  rw [account_eq_offset_add_prod, hoff_zero, huv_zero] at hacc
  simp at hacc

/-- If the terminal (equivalently, for a cycle, source) increment is positive, a
positive-length play has positive offset. -/
theorem playOffset_pos_of_endpoint_pos {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s t : σ} (p : FinitePlay step s t) (hlen : 0 < p.length)
    (hut : 0 < u t) : 0 < playOffset u ρ p :=
  lt_of_lt_of_le hut (le_playOffset_of_length_pos u ρ hu hρ p hlen)

/-! ### Cycles, reachability, and repetition -/

/-- A positive-length closed play at a vertex is a directed cycle. -/
def IsCycle {step : σ → σ → Prop} {v : σ} (p : FinitePlay step v v) : Prop :=
  0 < p.length

/-- The type of directed cycles at a vertex. -/
abbrev Cycle (step : σ → σ → Prop) (v : σ) :=
  {p : FinitePlay step v v // 0 < p.length}

/-- Vertex `v` is reachable from `s₀` when some finite play goes from `s₀` to `v`. -/
def Reachable {step : σ → σ → Prop} (s₀ v : σ) : Prop :=
  Nonempty (FinitePlay step s₀ v)

/-- Iterate a closed play: `playRepeat c 0` is the empty play and `playRepeat c (n+1)`
appends one more copy of `c`. -/
def playRepeat {step : σ → σ → Prop} {v : σ} (c : FinitePlay step v v) :
    ℕ → FinitePlay step v v
  | 0 => FinitePlay.start (step := step) v
  | n + 1 => playAppend (playRepeat c n) c

@[simp] theorem playRepeat_zero {step : σ → σ → Prop} {v : σ}
    (c : FinitePlay step v v) :
    playRepeat c 0 = FinitePlay.start (step := step) v := rfl

@[simp] theorem playRepeat_succ {step : σ → σ → Prop} {v : σ}
    (c : FinitePlay step v v) (n : ℕ) :
    playRepeat c (n + 1) = playAppend (playRepeat c n) c := rfl

@[simp] theorem length_playRepeat {step : σ → σ → Prop} {v : σ}
    (c : FinitePlay step v v) (n : ℕ) :
    (playRepeat c n).length = n * c.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [playRepeat_succ, length_playAppend, ih]
      ring

@[simp] theorem playProd_playRepeat {step : σ → σ → Prop} (ρ : σ → σ → ℝ)
    {v : σ} (c : FinitePlay step v v) (n : ℕ) :
    playProd ρ (playRepeat c n) = (playProd ρ c) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [playRepeat_succ, playProd_playAppend, ih, pow_succ]

/-- The transfer through a repeated cycle is the `n`-fold iterate of the transfer through
one copy. -/
theorem playTransfer_playRepeat {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) {v : σ} (c : FinitePlay step v v) (n : ℕ) (m : ℝ) :
    playTransfer u ρ (playRepeat c n) m =
      (fun x => playTransfer u ρ c x)^[n] m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      rw [playRepeat_succ, playTransfer_playAppend, ih m]
      rw [Function.iterate_succ_apply']

/-- Iterates of a map that preserves nonnegativity preserve nonnegativity. -/
theorem iterate_nonneg {f : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∀ (n : ℕ) (m : ℝ), 0 ≤ m → 0 ≤ f^[n] m := by
  intro n
  induction n with
  | zero =>
      intro m hm
      simpa using hm
  | succ n ih =>
      intro m hm
      rw [Function.iterate_succ_apply']
      exact hnonneg _ (ih m hm)

/-- A linear-growth lemma for iterates: if a map is at least `x + d` on nonnegative
inputs and preserves nonnegativity, its `n`-fold iterate grows by `n * d`. -/
theorem iterate_ge_add_mul {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ x, 0 ≤ x → x + d ≤ f x)
    (hnonneg : ∀ x, 0 ≤ x → 0 ≤ f x) :
    ∀ (n : ℕ) (m : ℝ), 0 ≤ m → m + (n : ℝ) * d ≤ f^[n] m := by
  intro n
  induction n with
  | zero =>
      intro m hm
      simp
  | succ n ih =>
      intro m hm
      have hprev_nonneg : 0 ≤ f^[n] m := iterate_nonneg hnonneg n m hm
      have hprev := ih m hm
      calc
        m + ((n + 1 : ℕ) : ℝ) * d = (m + (n : ℝ) * d) + d := by
          push_cast
          ring
        _ ≤ f^[n] m + d := by linarith
        _ ≤ f (f^[n] m) := hstep _ hprev_nonneg
        _ = f^[n + 1] m := by rw [Function.iterate_succ_apply']

/-- Linear lower bound on the transfer through `n` repeats of a cycle whose product is at
least `1`.  Positive offset gives unboundedness even in the critical product-`1` case. -/
theorem playTransfer_playRepeat_ge_linear {step : σ → σ → Prop} (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {v : σ} (c : FinitePlay step v v) (hP : 1 ≤ playProd ρ c) (n : ℕ)
    {m : ℝ} (hm : 0 ≤ m) :
    m + (n : ℝ) * playOffset u ρ c ≤
      playTransfer u ρ (playRepeat c n) m := by
  rw [playTransfer_playRepeat]
  refine iterate_ge_add_mul (playOffset_nonneg u ρ hu hρ c) ?_ ?_ n m hm
  · intro x hx
    rw [playTransfer_eq_offset_add_mul]
    have hxle : x ≤ playProd ρ c * x := by
      simpa using mul_le_mul_of_nonneg_right hP hx
    linarith
  · intro x hx
    exact playTransfer_nonneg u ρ hu hρ c hx

/-- **Unboundedness from a reachable cycle with product at least `1` and positive offset.**
Repeating the cycle gives linear growth, covering both the product-`>1` and the critical
product-`=1` cases. -/
theorem unbounded_of_reachable_cycle_pos_offset {step : σ → σ → Prop}
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s₀ v : σ} (p₀ : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (_hlen : 0 < c.length) (hP : 1 ≤ playProd ρ c)
    (hoff : 0 < playOffset u ρ c) :
    ∀ B : ℝ, ∃ t : σ, ∃ p : FinitePlay step s₀ t, B < p.account u ρ := by
  intro B
  have hm0 : 0 ≤ p₀.account u ρ := FinitePlay.account_nonneg u ρ hu hρ p₀
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - p₀.account u ρ) / playOffset u ρ c)
  refine ⟨v, playAppend p₀ (playRepeat c n), ?_⟩
  rw [account_playAppend]
  have hlin := playTransfer_playRepeat_ge_linear u ρ hu hρ c hP n hm0
  have hstar : B < p₀.account u ρ + (n : ℝ) * playOffset u ρ c := by
    have hd : 0 < playOffset u ρ c := hoff
    have hdiv := (div_lt_iff₀ hd).mp hn
    linarith
  exact lt_of_lt_of_le hstar hlin

/-- Unboundedness with the reachability hypothesis stated via `Reachable`. -/
theorem unbounded_of_reachable_cycle_pos_offset' {step : σ → σ → Prop}
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s₀ v : σ} (hreach : Reachable (step := step) s₀ v)
    (c : FinitePlay step v v) (hlen : 0 < c.length)
    (hP : 1 ≤ playProd ρ c) (hoff : 0 < playOffset u ρ c) :
    ∀ B : ℝ, ∃ t : σ, ∃ p : FinitePlay step s₀ t, B < p.account u ρ := by
  rcases hreach with ⟨p₀⟩
  exact unbounded_of_reachable_cycle_pos_offset u ρ hu hρ p₀ c hlen hP hoff

/-- Unboundedness from a reachable cycle whose account is positive and whose product is
at least `1`. -/
theorem unbounded_of_reachable_cycle_pos_account {step : σ → σ → Prop}
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s₀ v : σ} (p₀ : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hlen : 0 < c.length) (hP : 1 ≤ playProd ρ c)
    (hacc : 0 < c.account u ρ) :
    ∀ B : ℝ, ∃ t : σ, ∃ p : FinitePlay step s₀ t, B < p.account u ρ :=
  unbounded_of_reachable_cycle_pos_offset u ρ hu hρ p₀ c hlen hP
    (playOffset_pos_of_account_pos u ρ hu hρ c hlen hacc)

/-- Unboundedness from a reachable cycle with positive terminal increment and product at
least `1`. -/
theorem unbounded_of_reachable_cycle_endpoint_pos {step : σ → σ → Prop}
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    {s₀ v : σ} (p₀ : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hlen : 0 < c.length) (hP : 1 ≤ playProd ρ c)
    (huv : 0 < u v) :
    ∀ B : ℝ, ∃ t : σ, ∃ p : FinitePlay step s₀ t, B < p.account u ρ :=
  unbounded_of_reachable_cycle_pos_offset u ρ hu hρ p₀ c hlen hP
    (playOffset_pos_of_endpoint_pos u ρ hu hρ c hlen huv)

end SafeAgents.TwoRates.CycleAccount

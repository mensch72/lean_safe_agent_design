import SafeAgents.Models.Discount
import Trial.Analyst.MisspecCount

/-!
# Trial: the misspecification bounds are attained (plan task 8.2)

One family of models, with the parameters `s` and `f`: `go i` means that at most `i` events are to
come; at every event a person with the goal label `g` chooses the action `g`, and with
probability `s` they are in the room `g`, with probability `f` in a dead end, and otherwise in
`go (i - 1)`.  At `go 0` and in the dead end nothing further happens.  Two members of the
family have the same states and moves, so the interpretation map is the identity, and all of the
misspecification is in the landings.  Every event is discounted by `q`.

* `chain_error`: reality never lets the person in (`s = f = 0`), the model lets them in with
  probability `ε` at every event.  The number per move is `ε` (`misLand_chain`), and the error of
  the capability is exactly `errBound q ε n`, for every `q`, `ε` and `n`.  So
  `InterpMap.Comparable.gac_error_le` cannot be improved, and the orders `n ε` and
  `q ε / (1 - q)` of its two corollaries are right (`chain_error_ge`, `chain_error_disc`).
* `count_error`: the model expects every action to succeed, in reality it fails with probability
  `ε`.  The error of the power count of the `N + 1` goals is exactly
  `(N + 1) (1 - (1 - ε)^ζ)`, the bound of `InterpMap.Comparable.capCount_error_le`.
* `deadEnd_exact`: the two variants of the number differ.  The model sends the person into the dead
  end at every event, reality never does; the number per move is 1, its largest value, and all
  capabilities are equal, since for these goals the two landing states are worth the same.
-/

namespace SafeAgents.MisspecExample

/-- the signature: one person, one event type, one action per goal label

* `N`: there are `N + 1` goal labels and actions -/
def sig (N : ℕ) : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Fin (N + 1)
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => List.finRange (N + 1)

/-- the states

* `N`: there are `N + 1` rooms -/
inductive St (N : ℕ)
  /-- at most `i` events are to come

  * `i`: the events to go after the move -/
  | go (i : ℕ)
  /-- the dead end -/
  | fail
  /-- the room `g`

  * `g`: the goal label -/
  | cell (g : Fin (N + 1))
  deriving DecidableEq

/-- **the family of models**

* `N`: there are `N + 1` rooms
* `s`: the probability that an event lets the person into the room they aim at
* `f`: the probability that it takes them to the dead end

The result is an event game form over `ℚ`. -/
def game (N : ℕ) (s f : ℚ) : EventGameForm (sig N) (St N) ℚ where
  info := fun _ _ => ()
  pre := fun
    | .go (i + 1) => ⟨[(((), .go (i + 1)), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y a =>
    match y with
    | .go (i + 1) => ⟨[(.cell a, s), (.fail, f), (.go i, 1 - s - f)]⟩
    | _ => FinDist.pure .fail
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .go i => i
    | _ => 0

/-- the policy of a person with the goal label `g`: always the action `g`

* `N`: there are `N + 1` goal labels
* `g`: the goal label -/
def aim (N : ℕ) (g : Fin (N + 1)) : StatePolicy (sig N) (St N) ℚ := fun _ _ => FinDist.pure g

/-- the target set of a goal label: its room

* `N`: there are `N + 1` goal labels
* `g`: the goal label
* `x`: the state -/
def tgt (N : ℕ) (g : Fin (N + 1)) (x : St N) : Bool := decide (x = .cell g)

/-- the interpretation map: the identity on states, event types and actions

* `N`: there are `N + 1` rooms -/
def idMap (N : ℕ) : InterpMap (sig N) (sig N) (St N) (St N) := ⟨id, id, id⟩

/-- the capability with `i` events to go, as a number

* `q`: the discount factor of one event
* `s`, `f`: the probabilities of success and of the dead end -/
def val (q s f : ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => q * (s + (1 - s - f) * val q s f i)

variable {N : ℕ} {s f : ℚ}

/-- every member of the family with probabilities `s`, `f` is well formed

* `hs`, `hf`, `h`: `0 ≤ s`; `0 ≤ f`; `s + f ≤ 1`
* `N`: there are `N + 1` rooms
* `s`, `f`: the parameters, with `hs`, `hf`, `h`: non-negative, of sum at most one -/
theorem game_wf (hs : 0 ≤ s) (hf : 0 ≤ f) (h : s + f ≤ 1) : (game N s f).WF where
  pre_nonneg := by
    rintro ((_ | i) | _ | _) p hp <;> simp [game] at hp
    subst hp
    exact zero_le_one
  pre_mass := by
    rintro ((_ | i) | _ | _) <;> simp [game, EventGameForm.isTerminal, FinDist.mass]
  menu_ok := fun x p _ =>
    ⟨by simp [EventGameForm.menuAt, sig, List.finRange_succ], List.nodup_finRange _⟩
  chance_forced := fun _ _ _ h => by simp [sig] at h
  land_prob := by
    rintro ((_ | i) | _ | _) p ⟨w, hp, -⟩ a - <;> simp [game] at hp
    obtain ⟨rfl, -⟩ := hp
    refine ⟨fun r hr => ?_, by simp [game, FinDist.mass]⟩
    simp only [game, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hs
    · exact hf
    · show 0 ≤ 1 - s - f
      linarith
  rank_lt := by
    rintro ⟨x, e, y, a, z⟩ ⟨⟨w, hp, -⟩, -, ⟨w', hl, -⟩⟩
    rcases x with (_ | i) | _ | _ <;> simp [game] at hp
    obtain ⟨⟨-, rfl⟩, -⟩ := hp
    simp only [game, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [game]
  hold_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- the policy of every goal label is a policy

* `N`, `s`, `f`: the number of rooms (less one) and the parameters of the game form
* `g`: the goal label -/
theorem aim_isPolicy (g : Fin (N + 1)) : (aim N g).IsPolicyAtDraws (game N s f) where
  onMenu := fun _ _ _ _ => List.mem_finRange _
  prob := fun _ _ _ _ => FinDist.isProb_pure _

/-- an expectation under the law of one move at `go (i + 1)`, for the goal label `g`

* `N`, `s`, `f`: the number of rooms (less one) and the parameters of the game form
* `g`: the goal label
* `i`: the events to go after the move
* `F`: the integrand, a function of the move -/
theorem moveLaw_expect (g : Fin (N + 1)) (i : ℕ) (F : Move (sig N) (St N) → ℚ) :
    ((game N s f).moveLaw (aim N g) (.go (i + 1))).expect F
      = s * F ⟨.go (i + 1), (), .go (i + 1), g, .cell g⟩
        + (f * F ⟨.go (i + 1), (), .go (i + 1), g, .fail⟩
          + (1 - s - f) * F ⟨.go (i + 1), (), .go (i + 1), g, .go i⟩) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp [game, aim, FinDist.pure, FinDist.expect]

/-- **the capability in the family**: with `n` events to go it is `val q s f n`

* `hs`, `hf`, `h`: `0 ≤ s`; `0 ≤ f`; `s + f ≤ 1`
* `N`: there are `N + 1` rooms
* `s`, `f`: the parameters, with `hs`, `hf`, `h`: non-negative, of sum at most one
* `q`: the discount factor of one event
* `g`: the goal label
* `n`: the number of events to go -/
theorem gac_go (hs : 0 ≤ s) (hf : 0 ≤ f) (h : s + f ≤ 1) (q : ℚ) (g : Fin (N + 1)) (n : ℕ) :
    (game N s f).gac (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n) = val q s f n := by
  have hG := (game_wf (N := N) hs hf h).rank_lt
  have hσ := (aim_isPolicy (s := s) (f := f) g).onMenu
  have hb : ∀ n, (game N s f).gacBelow (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n)
      = val q s f n := by
    intro n
    induction n with
    | zero => exact (game N s f).gacBelow_of_terminal hG hσ _ _ _ rfl
    | succ n ih =>
      have hfail : (game N s f).gacBelow (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) .fail = 0 :=
        (game N s f).gacBelow_of_terminal hG hσ _ _ _ rfl
      have h1 : (game N s f).hit (tgt N g) ⟨.go (n + 1), (), .go (n + 1), g, .cell g⟩ = true := by
        simp [EventGameForm.hit, game, tgt]
      have h2 : (game N s f).hit (tgt N g) ⟨.go (n + 1), (), .go (n + 1), g, .fail⟩ = false := by
        simp [EventGameForm.hit, tgt]
      have h3 : (game N s f).hit (tgt N g) ⟨.go (n + 1), (), .go (n + 1), g, .go n⟩ = false := by
        simp [EventGameForm.hit, tgt]
      rw [(game N s f).gacBelow_of_not_terminal hG hσ _ _ _ rfl, moveLaw_expect, h1, h2, h3]
      simp only [↓reduceIte, Bool.false_eq_true, ih, hfail, val]
      ring
  unfold EventGameForm.gac
  rw [hb]
  simp [tgt]

/-- any two members of the family can be compared along the identity

* `hs`, `hf`, `h`, `hs'`: `0 ≤ s`; `0 ≤ f`; `s + f ≤ 1`; `0 ≤ s'`
* `hf'`, `h'`, `hq0`, `hq1`: `0 ≤ f'`; `s' + f' ≤ 1`; `0 ≤ q`; `q ≤ 1`
* `N`: there are `N + 1` rooms
* `s`, `f`, `s'`, `f'`: the parameters of reality and of the model, with `hs`, `hf`, `h` and `hs'`,
  `hf'`, `h'`: non-negative, of sum at most one
* `q`: the discount factor, with `hq0`, `hq1`: it lies in `[0, 1]`
* `g`: the goal label -/
theorem comparable (hs : 0 ≤ s) (hf : 0 ≤ f) (h : s + f ≤ 1) {s' f' : ℚ} (hs' : 0 ≤ s')
    (hf' : 0 ≤ f') (h' : s' + f' ≤ 1) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : Fin (N + 1)) :
    (idMap N).Comparable (game N s f) (aim N g) (fun _ => q) (game N s' f') (aim N g)
      (fun _ => q) q where
  wf := game_wf hs hf h
  wf' := game_wf hs' hf' h'
  pol := aim_isPolicy g
  pol' := aim_isPolicy g
  term := by rintro (_ | _ | _ | _) <;> rfl
  wp := fun _ _ => rfl
  weight := fun _ => rfl
  range := fun _ _ => ⟨hq0, le_rfl⟩
  range' := fun _ _ => ⟨hq0, le_rfl⟩
  q_nonneg := hq0
  q_le_one := hq1

/-- **the number per move in the family**: half the sum of the differences of the three
probabilities

* `N`: there are `N + 1` rooms
* `s`, `f`, `s'`, `f'`: the parameters of reality and of the model
* `i`: the events to go after the move
* `a`: the action -/
theorem misLand_eq (s f s' f' : ℚ) (i : ℕ) (a : Fin (N + 1)) :
    (idMap N).misLand (game N s f) (game N s' f') () (.go (i + 1)) a
      = (|s - s'| + (|f - f'| + |1 - s - f - (1 - s' - f')|)) / 2 := by
  have e : (([.cell a, .fail, .go i, .cell a, .fail, .go i] : List (St N)).toFinset)
      = {.cell a, .fail, .go i} := by
    ext z
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  simp only [InterpMap.misLand, FinDist.tv, FinDist.points, FinDist.map, game, idMap, id,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [FinDist.weight]

/-- the number per move of the chain is `ε`

* `hε`: `0 ≤ ε`
* `N`: there are `N + 1` rooms
* `ε`: the probability of success in the model, with `hε`: `0 ≤ ε`; in reality it is 0
* `i`, `a`: the events to go after the move, and the action -/
theorem misLand_chain {ε : ℚ} (hε : 0 ≤ ε) (i : ℕ) (a : Fin (N + 1)) :
    (idMap N).misLand (game N 0 0) (game N ε 0) () (.go (i + 1)) a = ε := by
  rw [misLand_eq]
  have h1 : (0 : ℚ) - ε = -ε := by ring
  have h2 : (1 : ℚ) - 0 - 0 - (1 - ε - 0) = ε := by ring
  rw [h1, h2, abs_neg, abs_of_nonneg hε, sub_self, abs_zero]
  ring

/-- with success only, the capability in the family is the error bound

* `q`, `ε`: the discount factor and the probability of success
* `n`: the number of events -/
theorem val_eq_errBound (q ε : ℚ) (n : ℕ) : val q ε 0 n = errBound q ε n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [val, errBound, ih, sub_zero]

/-- without success the capability is 0, whatever the probability of the dead end

* `q`, `f`: the discount factor and the probability of the dead end
* `n`: the number of events -/
theorem val_zero (q f : ℚ) (n : ℕ) : val q 0 f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [val, ih]; ring

/-- **the bound is attained**: the model's capability exceeds the one of reality by exactly
`errBound q ε n`, for every discount factor, every misspecification `ε` per move and every number
of events.

* `hε0`, `hε1`: `0 ≤ ε`; `ε ≤ 1`
* `N`: there are `N + 1` rooms
* `ε`: the misspecification per move (`misLand_chain`), with `hε0`, `hε1`: it lies in `[0, 1]`
* `q`: the discount factor of one event
* `g`: the goal label
* `n`: the number of events to go -/
theorem chain_error {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (q : ℚ) (g : Fin (N + 1)) (n : ℕ) :
    (game N ε 0).gac (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n)
      - (game N 0 0).gac (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n)
        = errBound q ε n := by
  rw [gac_go hε0 le_rfl (by simpa using hε1), gac_go le_rfl le_rfl (by norm_num), val_zero,
    val_eq_errBound, sub_zero]

/-- **the order `n ε` is right**: without discounting the error lies between `n ε (1 - n ε)` and
`n ε`, so it is `n ε` up to terms of second order.

* `hε0`, `hε1`: `0 ≤ ε`; `ε ≤ 1`
* `ε`: the misspecification per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `n`: the number of events -/
theorem chain_error_ge {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    n * ε * (1 - n * ε) ≤ errBound 1 ε n ∧ errBound 1 ε n ≤ n * ε := by
  have h2 := errBound_le_mul zero_le_one le_rfl hε0 hε1 n
  rw [one_mul] at h2
  refine ⟨?_, h2⟩
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    have h3 := errBound_le_mul zero_le_one le_rfl hε0 hε1 n
    rw [one_mul] at h3
    have h4 : ε * errBound 1 ε n ≤ ε * (n * ε) := mul_le_mul_of_nonneg_left h3 hε0
    have h5 : 0 ≤ (n : ℚ) * (ε * ε) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hε0 hε0)
    rw [errBound, Nat.cast_succ]
    nlinarith [ih h3, mul_nonneg hε0 hε0]

/-- **the order `q ε / (1 - q)` is right**: with the number `n` of events the error of the chain is
`q ε (1 - r^n) / (1 - r)` for `r = q (1 - ε)`; for large `n` this tends to
`q ε / (1 - q + q ε)`, which is `q ε / (1 - q)` up to terms of second order in `ε`.

* `h`: `q * (1 - ε) ≠ 1`
* `q`, `ε`: the discount factor and the misspecification, with `h`: `q (1 - ε) ≠ 1`
* `n`: the number of events -/
theorem chain_error_disc {q ε : ℚ} (h : q * (1 - ε) ≠ 1) (n : ℕ) :
    errBound q ε n = q * ε * (1 - (q * (1 - ε)) ^ n) / (1 - q * (1 - ε)) := by
  rw [errBound_eq_sum, geom_sum_eq h, ← neg_sub 1 ((q * (1 - ε)) ^ n), ← neg_sub 1 (q * (1 - ε)),
    neg_div_neg_eq, mul_div_assoc]

/-- **the bound for the power count is attained**: the model expects every action to succeed, in
reality it leads to the dead end with probability `ε`; the count of the `N + 1` goals is wrong by
exactly `(N + 1) (1 - (1 - ε)^ζ)`, with one event to go and no discounting.

* `hε0`, `hε1`: `0 ≤ ε`; `ε ≤ 1`
* `N`: there are `N + 1` rooms and goal labels
* `ε`: the misspecification, with `hε0`, `hε1`: it lies in `[0, 1]`
* `ζ`: the exponent of the count -/
theorem count_error {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ζ : ℕ) :
    (game N 1 0).capCount (fun _ => 1) (aim N) (tgt N) (fun _ => 0) ζ (List.finRange (N + 1))
        (.go 1)
      - (game N (1 - ε) ε).capCount (fun _ => 1) (aim N) (tgt N) (fun _ => 0) ζ
        (List.finRange (N + 1)) (.go 1)
        = (List.finRange (N + 1)).length * (1 - (1 - errBound 1 ε 1) ^ ζ) := by
  have h1 : val 1 1 0 1 = 1 := by norm_num [val]
  have h2 : val 1 (1 - ε) ε 1 = 1 - ε := by simp [val]
  have h3 : errBound 1 ε 1 = ε := by simp [errBound]
  have e1 : ∀ g, (game N 1 0).gac (fun _ => 1) (aim N g) (tgt N g) (fun _ => 0) (.go 1) = 1 :=
    fun g => (gac_go zero_le_one le_rfl (by norm_num) 1 g 1).trans h1
  have e2 : ∀ g, (game N (1 - ε) ε).gac (fun _ => 1) (aim N g) (tgt N g) (fun _ => 0) (.go 1)
      = 1 - ε := fun g => (gac_go (sub_nonneg.2 hε1) hε0 (by linarith) 1 g 1).trans h2
  simp only [EventGameForm.capCount, e1, e2, h3, one_pow, List.map_const', List.sum_replicate,
    nsmul_eq_mul]
  ring

/-- **the two variants of the number differ**: the model sends the person into the dead end at
every event, reality never does.  The number per move is 1, its largest value, and every
capability is equal in the two.

* `N`: there are `N + 1` rooms
* `q`: the discount factor of one event
* `g`: the goal label
* `n`: the number of events to go
* `a`: the action -/
theorem deadEnd_exact (q : ℚ) (g : Fin (N + 1)) (n : ℕ) (a : Fin (N + 1)) :
    (idMap N).misLand (game N 0 0) (game N 0 1) () (.go (n + 1)) a = 1 ∧
      (game N 0 1).gac (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n)
        = (game N 0 0).gac (fun _ => q) (aim N g) (tgt N g) (fun _ => 0) (.go n) := by
  constructor
  · rw [misLand_eq]
    norm_num
  · rw [gac_go le_rfl zero_le_one (by norm_num), gac_go le_rfl le_rfl (by norm_num), val_zero,
      val_zero]

/-- numbers: three events and a misspecification of 1/10 give an error of 271/1000 without
discounting (the linear bound is 3/10), and of 221949/1000000 with the discount factor 9/10 (the
linear bounds are 27/100 with three events and 9/10 for every horizon) -/
theorem chain_numbers : errBound (1 : ℚ) (1 / 10) 3 = 271 / 1000 ∧
    errBound (9 / 10 : ℚ) (1 / 10) 3 = 221949 / 1000000 := by
  norm_num [errBound]

end SafeAgents.MisspecExample

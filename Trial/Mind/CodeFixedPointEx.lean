import Trial.Mind.CodeFixedPointModel

/-!
# Trial: examples for codes that refer to codes, and to themselves (plan task 5.4, HX-4)

**The guessing game.**  A player's guess is a constant plus a factor times the guess that it
expects of the other player; the code of a player is its model of the game, and in this model the
other player holds a code again.  One world, `guessSpec` (the existing `iidWorld` with one reading:
a clock that runs for a number of steps), serves for all examples; they differ only in which code
the other player is believed to hold, `guessHeld`.

* **The value of a code**, `guess_innerStep`: over `N` steps, `N` times the constant plus the
  factor times the inner value.  `guess_refersAfter_iff`: the references.
* **Levels of nesting** (well nested).  `levels_nestLE_iff`: the code `k` has nesting depth exactly
  `k`; `levels_wellNested`; `levels_value`: the guesses are `50 (2/3)ᵏ`.  `twoLevels_agree`: the
  fixed-point construction gives the same as the evaluation along the order.
* **MARKED: codes that contain themselves**, the fixed-point construction.
  `guess_fixedPoint_existsUnique`: exactly one value if the factor times the horizon is less than 1,
  the instance for `fixedPoint_model_existsUnique`.  `self_fixedPoint_iff` (one code that contains
  itself): `self_equilibrium`, one solution; `self_noSolution`, none (`v = v + 1`);
  `self_everySolution`, every value (`v = v`).  `mutual_fixedPoint_iff`: two codes, each of which
  contains the other.
* **Two readings of a model that contains itself give different numbers.**  `self_readings_differ`:
  2 from the start state against 1 from the state that holds the code, over one step; over two
  steps the first has no solution and the second is 5/2.
-/

namespace SafeAgents
namespace Mind
namespace Guess

open EventGameForm

variable {C : Type}

/-! ### The world, and the value of a code -/

/-- **the guessing game**: the meaning of every code is a clock; the state `(c, k)` belongs to the
model of the player with the code `c`, with `k` steps left.

* `C`: the codes

The result is a meaning map on the codes `C`, on the states `C × ℕ`, over ℚ. -/
def guessSpec (C : Type) : CodeSpec C (iidSig Unit) (C × ℕ) ℚ (WaitLaw ℚ) :=
  ⟨fun _ => iidWorld [()] fun _ _ => 1⟩

/-- **the code that the other player is believed to hold**, in every state of a model.

* `C`: the codes
* `other`: the code that the player with the code `c` ascribes to the other player, if any
* `x`: the state, of the model of `x.1`

The result is `other x.1`. -/
def guessHeld (other : C → Option C) (x : C × ℕ) : Option C := other x.1

/-- **the guess as a metric**: at each step the constant plus the factor times the guess expected
of the other player.

* `C`: the codes
* `g`: the constant of each code
* `lam`: the factor of each code
* `c`: the code

The result is a metric in which the inner value enters linearly, with weight 1, factor 1 on the
continuation and nothing at the end. -/
def guessMetric (g lam : C → ℚ) (c : C) : LinearInnerMetric (iidSig Unit) (C × ℕ) ℚ where
  w _ := 1
  σ := iidChance
  g _ := g c
  lam _ := lam c
  κ _ := 1
  cont _ := 0

/-- the moves of the guessing game: the code stays, and one step passes.

* `C`: the codes
* `c`: the code whose meaning is taken (all have the same)
* `x`, `y`: the two states

The result is: `y` is a successor of `x` iff it has the same code and one step fewer. -/
theorem guess_succ_iff {c : C} {x y : C × ℕ} :
    ((guessSpec C).mean c).Succ x y ↔ y.1 = x.1 ∧ x.2 = y.2 + 1 := by
  constructor
  · rintro ⟨⟨⟨c₁, k⟩, e, ⟨c₂, k₂⟩, a, z⟩, ⟨hp, -, hl⟩, rfl, rfl⟩
    cases k with
    | zero => obtain ⟨w, hw, -⟩ := hp; simp [guessSpec, iidWorld] at hw
    | succ k =>
      obtain ⟨w, hw, -⟩ := hp
      simp only [guessSpec, iidWorld, List.map_cons, List.map_nil, List.mem_singleton,
        Prod.mk.injEq] at hw
      obtain ⟨⟨-, rfl, rfl⟩, -⟩ := hw
      have hz := FinDist.Charges.of_pure hl
      dsimp only at hz
      subst hz
      exact ⟨rfl, rfl⟩
  · obtain ⟨c₁, k₁⟩ := x
    obtain ⟨c₂, k⟩ := y
    rintro ⟨rfl, rfl⟩
    exact ⟨⟨(c₂, k + 1), (), (c₂, k + 1), (), (c₂, k)⟩,
      ⟨⟨1, by simp [guessSpec, iidWorld], one_ne_zero⟩, List.mem_singleton.2 rfl,
        FinDist.charges_pure _⟩, rfl, rfl⟩

/-- the guessing game satisfies the rank law.

* `C`: the codes
* `c`: the code

The result is `((guessSpec C).mean c).RankLaw`. -/
theorem guess_rankLaw (c : C) : ((guessSpec C).mean c).RankLaw := fun m hm => by
  have := (guess_succ_iff (c := c)).1 ⟨m, hm, rfl, rfl⟩
  show m.dst.2 < m.src.2
  omega

/-- the one policy is on the menus.

* `C`: the codes
* `c`: the code

The result is `iidChance.OnMenu ((guessSpec C).mean c)`. -/
theorem guess_onMenu (c : C) :
    (iidChance : StatePolicy (iidSig Unit) (C × ℕ) ℚ).OnMenu ((guessSpec C).mean c) :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- the law of the next move, where a step is left: one move with probability 1.

* `C`: the codes
* `c`: the code whose meaning is taken
* `c₀`, `n`: the state `(c₀, n + 1)`

The result is the list of this move with the weight 1. -/
theorem guess_moveLaw (c c₀ : C) (n : ℕ) :
    ((guessSpec C).mean c).moveLaw iidChance (c₀, n + 1)
      = ⟨[(⟨(c₀, n + 1), (), (c₀, n + 1), (), (c₀, n)⟩, 1)]⟩ := by
  simp [guessSpec, iidWorld, iidChance, moveLaw, FinDist.bind, FinDist.map, FinDist.pure]

/-- a linear value where no step is left is the continuation.

* `C`: the codes
* `c`: the code whose meaning is taken
* `c₀`: the code of the state
* `cm`, `κ`, `cont`: the contributions, the factors and the continuation

The result is the value at `(c₀, 0)`. -/
theorem guess_linValue_zero (c c₀ : C) (cm : Move (iidSig Unit) (C × ℕ) → ℚ)
    (κ : Move (iidSig Unit) (C × ℕ) → ℚ) (cont : C × ℕ → ℚ) :
    ((guessSpec C).mean c).linValue (fun _ => 1) iidChance cm κ cont (c₀, 0) = cont (c₀, 0) := by
  rw [linValue_eq _ (guess_rankLaw c) _ _ (guess_onMenu c)]
  have h1 : ((guessSpec C).mean c).isTerminal (c₀, 0) = true := rfl
  have h2 : ((guessSpec C).mean c).moveLaw iidChance (c₀, 0) = (⟨[]⟩ : FinDist ℚ _) := rfl
  rw [moveLawAt, h1, h2]
  simp [FinDist.reweight, FinDist.expect]

/-- a linear value where a step is left: the contribution of the step and the value after it.

* `C`: the codes
* `c`: the code whose meaning is taken
* `c₀`, `n`: the state `(c₀, n + 1)`
* `cm`, `κ`, `cont`: the contributions, the factors and the continuation

The result is the value at `(c₀, n + 1)` in terms of that at `(c₀, n)`. -/
theorem guess_linValue_succ (c c₀ : C) (cm : Move (iidSig Unit) (C × ℕ) → ℚ)
    (κ : Move (iidSig Unit) (C × ℕ) → ℚ) (cont : C × ℕ → ℚ) (n : ℕ) :
    ((guessSpec C).mean c).linValue (fun _ => 1) iidChance cm κ cont (c₀, n + 1)
      = cm ⟨(c₀, n + 1), (), (c₀, n + 1), (), (c₀, n)⟩
        + κ ⟨(c₀, n + 1), (), (c₀, n + 1), (), (c₀, n)⟩
          * ((guessSpec C).mean c).linValue (fun _ => 1) iidChance cm κ cont (c₀, n) := by
  rw [linValue_eq _ (guess_rankLaw c) _ _ (guess_onMenu c)]
  have h1 : ((guessSpec C).mean c).isTerminal (c₀, n + 1) = false := rfl
  rw [moveLawAt, h1, guess_moveLaw]
  simp [FinDist.reweight, FinDist.expect]

/-- **the value of a code in the guessing game**: over `N` steps, `N` times the constant plus the
factor times the value of the code ascribed to the other player (0 if there is none).

* `C`: the codes
* `other`: the code ascribed to the other player
* `g`, `lam`: the constant and the factor of each code
* `N`: the number of steps
* `c`: the code
* `q`: the inner values

The result is the equation. -/
theorem guess_innerStep (other : C → Option C) (g lam : C → ℚ) (N : ℕ) (c : C) (q : C → ℚ) :
    innerStep (guessSpec C) (fun c => (c, N)) (guessHeld other)
        (fun c => (guessMetric g lam c).toInner) c q
      = N * (g c + lam c * ((other c).map q).getD 0) := by
  show ((guessSpec C).mean c).linValue (fun _ => 1) iidChance
    (fun m => g c + lam c * ((other m.dst.1).map q).getD 0) (fun _ => 1) (fun _ => 0) (c, N) = _
  induction N with
  | zero => rw [guess_linValue_zero]; simp
  | succ n ih => rw [guess_linValue_succ, ih]; push_cast; ring

/-- **the references of the guessing game**: `c` refers after the start to the code that it
ascribes to the other player, if there is a step.

* `C`: the codes
* `other`: the code ascribed to the other player
* `N`: the number of steps
* `c`, `c'`: the two codes

The result is the equivalence. -/
theorem guess_refersAfter_iff (other : C → Option C) (N : ℕ) (c c' : C) :
    RefersAfter (guessSpec C) (fun c => (c, N)) (guessHeld other) c c' ↔
      0 < N ∧ other c = some c' := by
  constructor
  · rintro ⟨x, hx, hc⟩
    have h1 : x.1 = c := by
      clear hc
      induction hx with
      | single h => exact (guess_succ_iff.1 h).1
      | tail _ h ih => exact (guess_succ_iff.1 h).1.trans ih
    have h2 : x.2 < N := rank_lt_of_transGen (guess_rankLaw c) hx
    exact ⟨by omega, by rw [← h1]; exact hc⟩
  · rintro ⟨hN, hc⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hN
    exact ⟨(c, n), Relation.TransGen.single (guess_succ_iff.2 ⟨rfl, by simp⟩), hc⟩

/-! ### Levels of nesting -/

/-- **levels**: the player of level `k + 1` believes the other to be of level `k`; the player of
level 0 has no model of the other.

The result is the code ascribed to the other player, as a function of the level. -/
def levelBelow : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some k

/-- **the level is the nesting depth**, exactly.  This is the instance for the theorems on well
nested codes whose innermost model has a move and holds no code.

* `n`: the bound
* `k`: the level

The result is: the nesting depth of level `k` is at most `n` iff `k ≤ n`. -/
theorem levels_nestLE_iff (n k : ℕ) :
    NestLE (RefersAfter (guessSpec ℕ) (fun c => (c, 1)) (guessHeld levelBelow)) n k ↔ k ≤ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [NestLE, guess_refersAfter_iff, levelBelow]
    | succ k => simp [NestLE, guess_refersAfter_iff, levelBelow]
  | succ n ih =>
    cases k with
    | zero => simp [NestLE, guess_refersAfter_iff, levelBelow]
    | succ k =>
      constructor
      · intro h
        have := (ih k).1 (h k ((guess_refersAfter_iff _ _ _ _).2 ⟨Nat.one_pos, rfl⟩))
        omega
      · intro h k' hr
        obtain ⟨-, hk⟩ := (guess_refersAfter_iff _ _ _ _).1 hr
        obtain rfl : k = k' := Option.some.inj hk
        exact (ih k).2 (by omega)

/-- the levels are well nested: the hypothesis of `innerValue_existsUnique` can be met by codes that
refer to other codes.

The result is `WellNested` for the levels. -/
theorem levels_wellNested :
    WellNested (RefersAfter (guessSpec ℕ) (fun c => (c, 1)) (guessHeld levelBelow)) :=
  wellNested_of_nestLE fun k => ⟨k, (levels_nestLE_iff k k).2 le_rfl⟩

/-- **the guesses of the levels**: level 0 guesses 50, and every level two thirds of what it expects
of the level below (the guessing game of level-k reasoning).

* `q`: the candidate guesses

The result is: `q` solves the equation of the inner values iff `q k = 50 (2/3)ᵏ` at every level. -/
theorem levels_value (q : ℕ → ℚ) :
    (∀ k, q k = innerStep (guessSpec ℕ) (fun c => (c, 1)) (guessHeld levelBelow)
        (fun c => (guessMetric (fun k => if k = 0 then 50 else 0) (fun _ => 2 / 3) c).toInner) k q)
      ↔ ∀ k, q k = 50 * (2 / 3) ^ k := by
  simp only [guess_innerStep]
  constructor
  · intro h k
    induction k with
    | zero => rw [h 0]; simp [levelBelow]
    | succ k ih => rw [h (k + 1)]; simp [levelBelow, ih, pow_succ]; ring
  · intro h k
    cases k with
    | zero => rw [h 0]; simp [levelBelow]
    | succ k => rw [h (k + 1)]; simp [levelBelow, h k, pow_succ]; ring

/-! ### MARKED: codes that contain themselves -/

/-- **(fixed-point construction) the guessing game has exactly one solution if the factor times the
horizon is less than 1**, whichever codes the players ascribe to each other, themselves included.
This is the instance that meets the hypotheses of `fixedPoint_model_existsUnique`.

* `[Fintype C]`: `C` is finite
* `C`: the codes, finitely many
* `other`: the code ascribed to the other player (any)
* `g`, `lam`: the constant and the factor of each code
* `N`: the number of steps
* `q`: the bound
* `hq`: `q < 1`
* `hb`: `N |lam c| ≤ q` for every code

The result is that exactly one `v` solves the equation of the inner values. -/
theorem guess_fixedPoint_existsUnique [Fintype C] (other : C → Option C) (g lam : C → ℚ) (N : ℕ)
    {q : ℚ} (hq : q < 1) (hb : ∀ c, N * |lam c| ≤ q) :
    ∃! v : C → ℚ, ∀ c, v c = innerStep (guessSpec C) (fun c => (c, N)) (guessHeld other)
      (fun c => (guessMetric g lam c).toInner) c v := by
  refine fixedPoint_model_existsUnique guess_rankLaw _ _ guess_onMenu (fun c x => ?_)
    (fun _ _ _ => zero_le_one) hq fun c => ?_
  · obtain ⟨c₀, n⟩ := x
    cases n with
    | zero =>
      intro p hp
      have h2 : ((guessSpec C).mean c).moveLaw iidChance (c₀, 0) = (⟨[]⟩ : FinDist ℚ _) := rfl
      simp [guessMetric, moveLawAt, h2, FinDist.reweight] at hp
    | succ n =>
      intro p hp
      simp only [guessMetric, moveLawAt, guess_moveLaw, FinDist.reweight, List.map_cons,
        List.map_nil, List.mem_singleton] at hp
      rw [hp]
      norm_num
  · have key : ∀ n : ℕ, ((guessSpec C).mean c).linValue (fun _ => 1) iidChance
        (fun _ => |lam c|) (fun _ => 1) (fun _ => 0) (c, n) = n * |lam c| := by
      intro n
      induction n with
      | zero => rw [guess_linValue_zero]; simp
      | succ n ih => rw [guess_linValue_succ, ih]; push_cast; ring
    exact (key N).trans_le (hb c)

/-- (fixed-point construction) **one code that contains itself**: the equation of its value.

* `g`, `lam`: the constant and the factor
* `N`: the number of steps
* `v`: the candidate value

The result is: `v` solves the equation of the inner values iff `v = N (g + lam v)`. -/
theorem self_fixedPoint_iff (g lam : ℚ) (N : ℕ) (v : Unit → ℚ) :
    (∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, N)) (guessHeld some)
        (fun c => (guessMetric (fun _ => g) (fun _ => lam) c).toInner) c v)
      ↔ v () = N * (g + lam * v ()) := by
  simp only [guess_innerStep, Option.map_some, Option.getD_some]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- a code that contains itself is not well nested, so the theorems on well nested codes do not
apply to it.

The result is `¬ WellNested` for the code that ascribes itself to the other player. -/
theorem self_not_wellNested :
    ¬ WellNested (RefersAfter (guessSpec Unit) (fun c => (c, 1)) (guessHeld some)) := fun h =>
  not_rel_self_of_wf h () ((guess_refersAfter_iff _ _ _ _).2 ⟨Nat.one_pos, rfl⟩)

/-- **(fixed-point construction) the common model**: two thirds of the guess of a player with the
same model.  The only solution is 0, to which the guesses `50 (2/3)ᵏ` of the levels tend
[the limit is by hand].

* `v`: the candidate guess

The result is: `v` solves the equation iff `v () = 0`. -/
theorem self_equilibrium (v : Unit → ℚ) :
    (∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, 1)) (guessHeld some)
        (fun c => (guessMetric (fun _ => 0) (fun _ => 2 / 3) c).toInner) c v) ↔ v () = 0 := by
  rw [self_fixedPoint_iff]
  constructor <;> intro h <;> push_cast at * <;> linarith

/-- **(fixed-point construction) a model that contains itself without a solution**: a player who
guesses one more than a player with the same model, `v = v + 1`.

The result is that no value solves the equation of the inner values. -/
theorem self_noSolution :
    ¬ ∃ v : Unit → ℚ, ∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, 1)) (guessHeld some)
      (fun c => (guessMetric (fun _ => 1) (fun _ => 1) c).toInner) c v := by
  rintro ⟨v, hv⟩
  rw [self_fixedPoint_iff] at hv
  push_cast at hv
  linarith

/-- **(fixed-point construction) a model that contains itself with several solutions**: a player who
guesses the same as a player with the same model, `v = v`.

* `c`: an element of `Unit`
* `v`: any value

The result is that `v` solves the equation of the inner values. -/
theorem self_everySolution (v : Unit → ℚ) :
    ∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, 1)) (guessHeld some)
      (fun c => (guessMetric (fun _ => 0) (fun _ => 1) c).toInner) c v := by
  rw [self_fixedPoint_iff]
  push_cast
  ring

/-- **(fixed-point construction) two codes, each of which contains the other**: the first player
guesses 1 plus half of the guess of the second, the second half of the guess of the first.  Neither
code contains itself directly.

* `v`: the candidate guesses

The result is: `v` solves the equation iff the guesses are 4/3 and 2/3. -/
theorem mutual_fixedPoint_iff (v : Bool → ℚ) :
    (∀ c, v c = innerStep (guessSpec Bool) (fun c => (c, 1)) (guessHeld fun b => some !b)
        (fun c => (guessMetric (fun b => if b then 1 else 0) (fun _ => 1 / 2) c).toInner) c v)
      ↔ v true = 4 / 3 ∧ v false = 2 / 3 := by
  simp only [guess_innerStep, Bool.forall_bool, Option.map_some, Option.getD_some, Bool.not_false,
    Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨h1, h2⟩
    push_cast at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    norm_num

/-- **the two evaluations agree where the codes are well nested**: the instance for
`fixedPoint_model_eq_innerBelow`, two codes of which `true` ascribes `false` to the other player and
`false` ascribes none.  The factors may be of any size.

* `g`, `lam`: the constant and the factor of each code
* `bot`: the default values

The result is that the fixed-point construction and the evaluation along the order `false < true`
give the same values. -/
theorem twoLevels_agree (g lam bot : Bool → ℚ) :
    fixedPointValue
        (innerCoeff (guessSpec Bool) (fun c => (c, 1))
          (guessHeld fun b => if b then some false else none) (guessMetric g lam))
        (innerConst (guessSpec Bool) (fun c => (c, 1)) (guessMetric g lam))
      = innerBelow (lt := (· < ·)) wellFounded_lt
        (innerStep (guessSpec Bool) (fun c => (c, 1))
          (guessHeld fun b => if b then some false else none)
          fun c => (guessMetric g lam c).toInner) bot := by
  refine fixedPoint_model_eq_innerBelow guess_rankLaw _ _ guess_onMenu wellFounded_lt ?_ bot
  intro c c' h
  obtain ⟨-, hc⟩ := (guess_refersAfter_iff _ _ _ _).1 h
  cases c with
  | false => simp at hc
  | true =>
    obtain rfl : false = c' := by simpa using hc
    exact Bool.false_lt_true

/-! ### Two readings of a model that contains itself -/

/-- the value of the model that contains itself, read from the state that holds the code.

* `q`: the values of the pairs of a code and a state
* `hq`: they solve the equation of the inner values for the pairs, with the constant 1 and the
  factor 1/2

The result is: 1 with one step left, and 5/2 with two. -/
theorem self_atState_value {q : Unit × (Unit × ℕ) → ℚ}
    (hq : ∀ p, q p = innerStep (guessSpec Unit).atState Prod.snd (heldAt (guessHeld some))
      (fun _ => (guessMetric (fun _ : Unit => 1) (fun _ => 1 / 2) ()).toInner) p q) :
    q ((), ((), 1)) = 1 ∧ q ((), ((), 2)) = 5 / 2 := by
  have h : ∀ n : ℕ, q ((), ((), n)) = ((guessSpec Unit).mean ()).linValue (fun _ => 1) iidChance
      (fun _ => 1) (fun _ => 1 + 1 / 2) (fun _ => 0) ((), n) := fun n =>
    atState_eq_linValue (guess_rankLaw ()) Prod.fst (fun _ => 1) (guess_onMenu ()) (fun _ => 1)
      (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) hq () ((), n)
  have h1 : q ((), ((), 1)) = 1 := by
    rw [h, guess_linValue_succ, guess_linValue_zero]; norm_num
  refine ⟨h1, ?_⟩
  rw [h, guess_linValue_succ, ← h, h1]
  norm_num

/-- **the two readings of a model that contains itself are different quantities**: a player who
values each step at 1 plus half of the value of a player with the same model.

Read from its start state (the marked fixed-point construction) the value over one step is 2, and
over two steps there is none.  Read from the state that holds the code, with the horizon left
there, it is 1 over one step and 5/2 over two; this reading always has exactly one solution.

The result has three parts: the solutions of the first reading over one step; that it has none
over two steps; and the solution of the second reading with its values. -/
theorem self_readings_differ :
    (∀ v : Unit → ℚ, (∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, 1)) (guessHeld some)
        (fun c => (guessMetric (fun _ => 1) (fun _ => 1 / 2) c).toInner) c v) ↔ v () = 2) ∧
    (¬ ∃ v : Unit → ℚ, ∀ c, v c = innerStep (guessSpec Unit) (fun c => (c, 2)) (guessHeld some)
        (fun c => (guessMetric (fun _ => 1) (fun _ => 1 / 2) c).toInner) c v) ∧
    ∃ q : Unit × (Unit × ℕ) → ℚ,
      (∀ p, q p = innerStep (guessSpec Unit).atState Prod.snd (heldAt (guessHeld some))
        (fun _ => (guessMetric (fun _ : Unit => 1) (fun _ => 1 / 2) ()).toInner) p q) ∧
      q ((), ((), 1)) = 1 ∧ q ((), ((), 2)) = 5 / 2 := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [self_fixedPoint_iff]
    constructor <;> intro h <;> push_cast at * <;> linarith
  · rintro ⟨v, hv⟩
    rw [self_fixedPoint_iff] at hv
    push_cast at hv
    linarith
  · obtain ⟨q, hq, -⟩ := innerValue_existsUnique (cs := (guessSpec Unit).atState)
      (start := Prod.snd) (codeOf := heldAt (guessHeld some))
      (M := fun _ => (guessMetric (fun _ : Unit => 1) (fun _ => 1 / 2) ()).toInner)
      (fun _ => guess_rankLaw ())
      (wellNested_atState (fun _ => guess_rankLaw ()) fun _ _ _ _ => le_rfl)
      (fun _ => guess_onMenu ())
    exact ⟨q, hq, self_atState_value hq⟩

end Guess
end Mind
end SafeAgents

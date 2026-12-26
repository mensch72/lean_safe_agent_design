import SafeAgents.Mind.CodeOrder
import SafeAgents.Mind.CodeFinite

/-!
# How deep models are nested inside models, and when cutting the nesting off is exact

* **The nesting depth.**  `NestLE R n c`: below `c` there are at most `n` levels of inner models.
  `rankRec_eq_of_nestLE`: the evaluation that is cut off after `n + 1` levels (the iterate
  `rankRec` of the core from any default) is exact at `c`; `nestLE_iff_cut`: for no smaller number
  of levels is this so for every step.
* **Well-founded order and finite depth are the same here.**  A form is finite, so a code refers to
  finitely many codes (`refersAfter_finite`); hence `wellNested_iff_nestLE_refersAfter`: the codes
  are well nested if and only if every code has a finite nesting depth.  The order of the plan and
  the finite nesting depth of the design document are one hypothesis.
* **The order by the horizon.**  `nestLE_of_horizon`: if an inner model has at most the horizon
  that is left where its code is read, the codes are well nested, with the rank of the start state
  as a bound on the depth.  Met by the urn of a count, `urnSpec_wellNested`.
* **Codes paired with a state.**  `CodeSpec.atState`: the inner model is read from the state that
  holds its code, not from the start state of the code.  `wellNested_atState`: well nested without
  any order on the codes, as soon as handing over to the model held does not lengthen the horizon.
  Met by the self-model, `selfModel_wellNested_atState`, which from its own start state is not well
  nested (`selfModel_not_wellNested`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω C β : Type}

/-! ### The nesting depth -/

/-- **the nesting depth of `c` along `R` is at most `n`**: every chain of references that begins at
`c` has at most `n` steps.

Depth 0: `c` reads no code.  Depth at most `n + 1`: the codes that `c` reads have depth at most
`n`.

* `C`: the codes
* `R`: the references

The result is a predicate of the bound `n` and the code `c`. -/
def NestLE (R : C → C → Prop) : ℕ → C → Prop
  | 0, c => ∀ c', ¬ R c c'
  | n + 1, c => ∀ c', R c c' → NestLE R n c'

/-- a bound on the nesting depth can be raised by one.

* `n`: the number of levels of inner models (implicit)
* `c`: the code (implicit)
* `C`: the codes
* `R`: the references

The result is: `NestLE R n c` implies `NestLE R (n + 1) c`, for all `n` and `c`. -/
theorem NestLE.succ {R : C → C → Prop} : ∀ {n : ℕ} {c : C}, NestLE R n c → NestLE R (n + 1) c
  | 0, _, h => fun c' hr => absurd hr (h c')
  | _ + 1, _, h => fun c' hr => (h c' hr).succ

/-- a bound on the nesting depth can be raised.

* `C`: the codes
* `R`: the references
* `n`, `m`: the two bounds
* `hnm`: `n ≤ m`
* `c`: the code
* `h`: the nesting depth of `c` is at most `n`

The result is `NestLE R m c`. -/
theorem NestLE.mono {R : C → C → Prop} {n m : ℕ} (hnm : n ≤ m) {c : C} (h : NestLE R n c) :
    NestLE R m c := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- **the evaluation cut off at a finite nesting depth is exact** at every code of at most this
depth: `n + 1` levels are evaluated, the model of `c` and `n` levels of inner models, and what is
nested deeper is replaced by a default.

* `n`: the number of levels of inner models
* `c`: the code
* `C`: the codes
* `β`: the values
* `R`: the references
* `Φ`: the step
* `hΦ`: `Φ` reads only along `R`
* `q`: a solution of `q c = Φ c q`
* `hq`: it solves the equation
* `bot`: the default values (any)

The result is: if the nesting depth of `c` is at most `n` and `n < k`, then
`rankRec Φ bot k c = q c`. -/
theorem rankRec_eq_of_nestLE {R : C → C → Prop} {Φ : C → (C → β) → β} (hΦ : ReadsOnly R Φ)
    {q : C → β} (hq : ∀ c, q c = Φ c q) (bot : C → β) :
    ∀ (n : ℕ) (c : C), NestLE R n c → ∀ k, n < k → rankRec Φ bot k c = q c
  | _, _, _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, c, h, k + 1, _ => (hΦ c _ _ fun c' hr => absurd hr (h c')).trans (hq c).symm
  | n + 1, c, h, k + 1, hk =>
    (hΦ c _ _ fun c' hr =>
      rankRec_eq_of_nestLE hΦ hq bot n c' (h c' hr) k (by omega)).trans (hq c).symm

/-- a number that falls along the references bounds the nesting depth.

* `C`: the codes
* `R`: the references
* `ht`: a number for each code
* `h`: every code read has a smaller number than its reader
* `c`: the code

The result is that the nesting depth of `c` is at most `ht c`. -/
theorem nestLE_of_height {R : C → C → Prop} {ht : C → ℕ} (h : ∀ c c', R c c' → ht c' < ht c)
    (c : C) : NestLE R (ht c) c := by
  have key : ∀ n c, ht c ≤ n → NestLE R n c := by
    intro n
    induction n with
    | zero => intro c hc c' hr; have := h c c' hr; omega
    | succ n ih => intro c hc c' hr; exact ih c' (by have := h c c' hr; omega)
  exact key _ c le_rfl

/-- codes of finite nesting depth are well nested.

* `C`: the codes
* `R`: the references
* `h`: every code has a finite nesting depth

The result is `WellNested R`. -/
theorem wellNested_of_nestLE {R : C → C → Prop} (h : ∀ c, ∃ n, NestLE R n c) : WellNested R := by
  have key : ∀ n c, NestLE R n c → Acc (fun c' c => R c c') c := by
    intro n
    induction n with
    | zero => exact fun c hc => ⟨c, fun c' hr => absurd hr (hc c')⟩
    | succ n ih => exact fun c hc => ⟨c, fun c' hr => ih c' (hc c' hr)⟩
  exact ⟨fun c => let ⟨n, hn⟩ := h c; key n c hn⟩

/-- **if every code reads finitely many codes, well nested means finite nesting depth**.

* `C`: the codes
* `R`: the references
* `hfin`: every code reads finitely many codes

The result is the equivalence of `WellNested R` and a finite nesting depth of every code. -/
theorem wellNested_iff_nestLE {R : C → C → Prop} (hfin : ∀ c, {c' | R c c'}.Finite) :
    WellNested R ↔ ∀ c, ∃ n, NestLE R n c := by
  refine ⟨fun hW c => ?_, wellNested_of_nestLE⟩
  induction c using hW.induction with
  | _ c ih =>
    choose! f hf using ih
    refine ⟨(hfin c).toFinset.sup f + 1, fun c' hr => (hf c' hr).mono ?_⟩
    exact Finset.le_sup (f := f) ((hfin c).mem_toFinset.2 hr)

/-- when the test step is false.

* `C`: the codes
* `R`: the references
* `c`: the code
* `q`: the old truth values

The result is: `chainStep R c q` is false iff `q` is false at every code that `c` reads. -/
theorem chainStep_eq_false_iff (R : C → C → Prop) (c : C) (q : C → Bool) :
    chainStep R c q = false ↔ ∀ c', R c c' → q c' = false := by
  simp [chainStep]

/-- **the depth of the cut cannot be smaller**: the evaluation cut off after `n + 1` levels is
exact at `c` for every step along `R` and every default if and only if the nesting depth of `c` is
at most `n` (truth values are enough to see it).

* `C`: the codes
* `R`: the references
* `n`: the number of levels of inner models
* `c`: the code

The result is the equivalence. -/
theorem nestLE_iff_cut (R : C → C → Prop) (n : ℕ) (c : C) :
    NestLE R n c ↔ ∀ Φ : C → (C → Bool) → Bool, ReadsOnly R Φ → ∀ q, (∀ c, q c = Φ c q) →
      ∀ bot, rankRec Φ bot (n + 1) c = q c := by
  refine ⟨fun h Φ hΦ q hq bot => rankRec_eq_of_nestLE hΦ hq bot n c h _ n.lt_succ_self,
    fun h => ?_⟩
  have h0 := h _ (chainStep_readsOnly R) _ (chainStep_false R) fun _ => true
  have key : ∀ n c, rankRec (chainStep R) (fun _ => true) (n + 1) c = false → NestLE R n c := by
    intro n
    induction n with
    | zero => exact fun c hc c' hr => Bool.noConfusion ((chainStep_eq_false_iff R c _).1 hc c' hr)
    | succ n ih => exact fun c hc c' hr => ih c' ((chainStep_eq_false_iff R c _).1 hc c' hr)
  exact key n c h0

/-! ### References between codes with a meaning -/

/-- **a code refers to finitely many codes**, since its meaning is a finite form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `c`: the code

The result is that the set of the codes `c'` with `RefersAfter cs start codeOf c c'` is finite. -/
theorem refersAfter_finite [Zero K] {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw)
    (start : C → X) (codeOf : X → Option C) (c : C) :
    {c' | RefersAfter cs start codeOf c c'}.Finite := by
  refine (((reachable_finite (hG c) (start c)).image codeOf).preimage
    (Option.some_injective C).injOn).subset ?_
  rintro c' ⟨x, hx, hc⟩
  exact ⟨x, hx.to_reflTransGen, hc⟩

/-- **HX-4: the well-founded order and the finite nesting depth are the same hypothesis**, for the
references between codes whose meanings are finite forms.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes (any type)
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any

The result is the equivalence of `WellNested (RefersAfter cs start codeOf)` and a finite nesting
depth of every code. -/
theorem wellNested_iff_nestLE_refersAfter [Zero K] {cs : CodeSpec C S X K D}
    (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X) (codeOf : X → Option C) :
    WellNested (RefersAfter cs start codeOf) ↔ ∀ c, ∃ n, NestLE (RefersAfter cs start codeOf) n c :=
  wellNested_iff_nestLE (refersAfter_finite hG start codeOf)

/-! ### The order by the horizon -/

/-- the rank falls along one or more moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `x`, `y`: the two states
* `h`: `y` is reached from `x` by at least one move

The result is `G.rank y < G.rank x`. -/
theorem rank_lt_of_transGen [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw) {x y : X}
    (h : Relation.TransGen G.Succ x y) : G.rank y < G.rank x := by
  induction h with
  | single h => obtain ⟨m, hm, rfl, rfl⟩ := h; exact hG m hm
  | tail _ h ih => obtain ⟨m, hm, rfl, rfl⟩ := h; exact (hG m hm).trans ih

/-- **inner models with no longer a horizon than what is left**: if the meaning of the code held in
a state starts with at most the rank that is left in this state, then the nesting depth of a code
is at most the rank of its start state, its horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `h`: where the code `c'` is held in the meaning of `c`, after the start, the horizon of `c'` is at
  most the rank left
* `c`: the code

The result is the bound on the nesting depth of `c`; with `wellNested_of_nestLE` the codes are well
nested. -/
theorem nestLE_of_horizon [Zero K] {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw)
    {start : C → X} {codeOf : X → Option C}
    (h : ∀ c c' x, Relation.TransGen (cs.mean c).Succ (start c) x → codeOf x = some c' →
      (cs.mean c').rank (start c') ≤ (cs.mean c).rank x) (c : C) :
    NestLE (RefersAfter cs start codeOf) ((cs.mean c).rank (start c)) c :=
  nestLE_of_height (ht := fun c => (cs.mean c).rank (start c))
    (fun c c' ⟨x, hx, hc⟩ => (h c c' x hx hc).trans_lt (rank_lt_of_transGen (hG c) hx)) c

/-- a move of the urn of a count: one reading is drawn and added, and one fewer is left.

* `K`, `Ω`: the scalars and the readings
* `[Field K]`, `[DecidableEq Ω]`: as in `urnSpec`
* `obs`: the listed readings
* `α`: the pseudo-counts
* `c`: the code whose meaning is taken (all have the same)
* `x`, `y`: the state and its successor
* `h`: `y` is a successor of `x`

The result is: the count grows by one element, and the number of the readings left falls by one. -/
theorem urnSpec_succ [Field K] [DecidableEq Ω] {obs : List Ω} {α : Ω → ℕ} {c : Counts Ω}
    {x y : Counts Ω × ℕ} (h : ((urnSpec (K := K) obs α).mean c).Succ x y) :
    Multiset.card y.1 = Multiset.card x.1 + 1 ∧ x.2 = y.2 + 1 := by
  obtain ⟨⟨⟨c₁, k⟩, e, ⟨c₂, k₂⟩, a, z⟩, ⟨hp, -, hl⟩, rfl, rfl⟩ := h
  cases k with
  | zero => obtain ⟨w, hw, -⟩ := hp; simp [urnSpec] at hw
  | succ k =>
    obtain ⟨ω, -, he⟩ := FinDist.charges_map_iff.1 hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hz := FinDist.Charges.of_pure hl
    dsimp only at hz
    subst hz
    simp

/-- **the counts are well nested by the horizon**: in the urn of a count the learner itself holds
the count, and after one reading it holds a larger count with fewer readings left.  This is the
instance for `nestLE_of_horizon`; from the start state on, the count refers to itself
(`urnSpec_refers_self`).

* `K`, `Ω`: the scalars and the readings
* `[Field K]`, `[DecidableEq Ω]`: as in `urnSpec`
* `obs`: the listed readings
* `α`: the pseudo-counts
* `N`: the number of readings in all
* `c`: the count

The result is that the nesting depth of `c` is at most the number `N - |c|` of the readings left. -/
theorem urnSpec_wellNested [Field K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) (N : ℕ)
    (c : Counts Ω) :
    NestLE (RefersAfter (urnSpec (K := K) obs α) (urnStart N) fun y => some y.1)
      (N - Multiset.card c) c := by
  have hG : ∀ c, ((urnSpec (K := K) obs α).mean c).RankLaw := fun c m hm => by
    have := (urnSpec_succ (c := c) ⟨m, hm, rfl, rfl⟩).2
    show m.dst.2 < m.src.2
    omega
  refine nestLE_of_horizon hG (fun c c' x hx hc => ?_) c
  obtain rfl : x.1 = c' := Option.some.inj hc
  have key : ∀ y, Relation.TransGen ((urnSpec (K := K) obs α).mean c).Succ (urnStart N c) y →
      Multiset.card y.1 + y.2 = Multiset.card c + (N - Multiset.card c) := by
    intro y hy
    induction hy with
    | single h => have := urnSpec_succ h; simp only [urnStart] at this; omega
    | tail _ h ih => have := urnSpec_succ h; omega
  have := key x hx
  show N - Multiset.card x.1 ≤ x.2
  omega

/-! ### Codes paired with the state where they are read -/

/-- **codes paired with a state**: the pair `(c, x)` means the model of `c`, started at `x`.

A quantity of such pairs reads an inner model from the state that holds its code, that is, with
the horizon that is left there; a quantity of codes reads it from the start state of the code.
The two are different quantities.

* `C`: the codes
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `cs`: the meaning map

The result is a meaning map on the pairs, `(c, x) ↦ cs.mean c`; the start state of a pair is its
second component. -/
def CodeSpec.atState (cs : CodeSpec C S X K D) : CodeSpec (C × X) S X K D :=
  ⟨fun p => cs.mean p.1⟩

/-- the code held in a state, paired with this state.

* `C`, `X`: the codes and the states
* `codeOf`: the code held in each state, if any
* `x`: the state

The result is `(c, x)` where `x` holds `c`, and nothing where `x` holds no code. -/
def heldAt (codeOf : X → Option C) (x : X) : Option (C × X) := (codeOf x).map fun c => (c, x)

/-- **pairs of a code and a state are well nested without any order on the codes**, if handing over
to the model of the code held does not lengthen the horizon.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `codeOf`: the code held in each state, if any
* `h`: where `x` holds `c'`, its rank in the meaning of `c'` is at most its rank in that of any `c`

The result is `WellNested` for the references between the pairs. -/
theorem wellNested_atState [Zero K] {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw)
    {codeOf : X → Option C}
    (h : ∀ c c' x, codeOf x = some c' → (cs.mean c').rank x ≤ (cs.mean c).rank x) :
    WellNested (RefersAfter cs.atState Prod.snd (heldAt codeOf)) := by
  refine wellNested_of_nestLE fun p => ⟨_, nestLE_of_horizon (fun p => hG p.1) ?_ p⟩
  rintro ⟨c, x₀⟩ ⟨c', x'⟩ x - hc
  obtain ⟨c₁, hc₁, he⟩ := Option.map_eq_some_iff.1 hc
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact h c _ _ hc₁

/-- **the self-model is well nested when it is read where it is held**: the instance for
`wellNested_atState`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `C`: the readings and the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor

The result is `WellNested` for the pairs of a code and a state of `SelfModel G see`. -/
theorem selfModel_wellNested_atState [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (see : Sensor S X Ω) :
    WellNested (RefersAfter (SelfModel (C := C) G see).atState Prod.snd
      (heldAt fun z => some z.2)) :=
  wellNested_atState (fun _ => withMind_rankLaw G see (fun c _ => c) hG) fun _ _ _ _ => le_rfl

/-- **the self-model is not well nested from its own start state**, as soon as it has one move: the
code is kept, so a code contains itself.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `C`: the readings and the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `[Nonempty C]`: there is a code
* `G`: the form
* `see`: the sensor
* `x₀`, `y`: the start state and a successor
* `h`: some move leads from `x₀` to `y`

The result is `¬ WellNested` for the references between the codes of `SelfModel G see`, with the
start state `(x₀, c)` of `c`. -/
theorem selfModel_not_wellNested [Zero K] [Nonempty C] {G : EventGameForm S X K D}
    (see : Sensor S X Ω) {x₀ y : X} (h : G.Succ x₀ y) :
    ¬ WellNested (RefersAfter (SelfModel (C := C) G see) (fun c => (x₀, c))
      fun z => some z.2) := by
  intro hW
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨m, hm, rfl, rfl⟩ := h
  have hmv : (withMind G see fun (c : C) _ => c).IsMove
      ⟨(m.src, c), m.e, (m.y, c), m.a, (m.dst, c)⟩ := (G.augment_isMove _ _ _).2 ⟨hm, rfl, rfl⟩
  exact not_rel_self_of_wf hW c
    ⟨(m.dst, c), Relation.TransGen.single ⟨_, hmv, rfl, rfl⟩, rfl⟩

end Mind
end SafeAgents

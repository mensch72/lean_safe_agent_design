import SafeAgents.Mind.CodeDepth

/-!
# Linear values that read the values of inner models (plan task 5.4)

A quantity of a code is evaluated in the meaning of the code, and its contributions read the same
quantity of the codes held in the states of this meaning, for example an AI player's estimate of
power in a model in which another AI player estimates power.

* **The quantity.**  `InnerMetric`: a linear metric whose contribution of a move reads the inner
  value of the code held where the move lands, if there is one; `innerStep`: its value from the
  start state of a code, given the inner values.
* **It reads only along the references after the start.**  `linValue_congr_moves`: a linear value
  depends on the contributions of the moves that can be reached only; `innerStep_readsOnly`.
* **Theorems for well nested codes.**  `innerValue_existsUnique`: the equation `q = innerStep q`
  has exactly one solution; `innerValue_eq_innerBelow`: every well-founded order that contains the
  references computes it; `innerValue_cut`: the evaluation cut off after more levels than the
  nesting depth is exact; `innerValue_cut_exists`: so for every code some finite depth is enough.
* **A model that contains itself, read where it is held.**  `linValue_absorb`,
  `atState_eq_linValue`: for codes with one common meaning, read from the state that holds them,
  the value is an ordinary linear value, whose factor on the continuation is `κ + lam`, the inner
  weight added to the outer one.  No order on codes and no fixed point are needed.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D C V : Type}

/-! ### The quantity -/

/-- **a linear metric whose contributions read an inner value**: the data of `linValue`, where the
contribution of a move is a function of the inner value of the code held at its landing state.

The inner value enters at the landing state, since there the code is held after the update; it is
absent (`none`) where the state holds no code.  Any function of it is allowed, not only a linear
one.

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `V`: the values, outer and inner

The result is the type of such metrics; each code has its own (`C → InnerMetric S X K V`), for
example since its policy is its own. -/
structure InnerMetric (S : GameSig) (X K V : Type) where
  /-- the weight of each move -/
  w : Move S X → K
  /-- the state policy -/
  σ : StatePolicy S X K
  /-- the contribution of a move, given the inner value of the code held where it lands, if any -/
  cm : Move S X → Option V → V
  /-- the factor of each move on the value of its landing state -/
  κ : Move S X → K
  /-- the continuation value at terminal states -/
  cont : X → V

/-- **the value of a code, given the inner values**: the linear value of its meaning from its start
state, with the inner values put into the contributions.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `c`: the code
* `q`: the inner values, a value for each code

The result is the value of `c`.  The inner values are right if `q c = innerStep … c q` for every
code `c`. -/
noncomputable def innerStep [Semiring K] [AddCommMonoid V] [Module K V] (cs : CodeSpec C S X K D)
    (start : C → X) (codeOf : X → Option C) (M : C → InnerMetric S X K V) (c : C) (q : C → V) :
    V :=
  (cs.mean c).linValue (M c).w (M c).σ (fun m => (M c).cm m ((codeOf m.dst).map q)) (M c).κ
    (M c).cont (start c)

/-! ### It reads only along the references after the start -/

/-- **a linear value depends only on the contributions of the moves that can be reached**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `hG`: `G` satisfies the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `cm`, `cm'`: the two contributions
* `κ`: the factor of each move
* `cont`: the continuation value
* `x`: the state
* `h`: `cm` and `cm'` agree at the moves whose source is reached from `x`

The result is the equation of the two linear values at `x`. -/
theorem linValue_congr_moves [Semiring K] [AddCommMonoid V] [Module K V]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (w : Move S X → K) {σ : StatePolicy S X K}
    (hσ : σ.OnMenu G) {cm cm' : Move S X → V} (κ : Move S X → K) (cont : X → V) (x : X)
    (h : ∀ m, G.IsMove m → Relation.ReflTransGen G.Succ x m.src → cm m = cm' m) :
    G.linValue w σ cm κ cont x = G.linValue w σ cm' κ cont x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.linValue_eq hG w σ hσ, G.linValue_eq hG w σ hσ]
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hm, -⟩ := G.moveLawAt_charges hσ ⟨p.2, hp, hp0⟩
    have hlt : G.rank p.1.dst < n := by rw [← hn, ← hs]; exact hG _ hm
    rw [h p.1 hm (by rw [hs]), ih _ hlt p.1.dst (fun m hm' hr =>
      h m hm' (Relation.ReflTransGen.head ⟨p.1, hm, hs, rfl⟩ hr)) rfl]

/-- **the value of a code reads the inner values only of the codes it refers to after the start**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only

The result is `ReadsOnly (RefersAfter cs start codeOf) (innerStep cs start codeOf M)`. -/
theorem innerStep_readsOnly [Semiring K] [AddCommMonoid V] [Module K V] {cs : CodeSpec C S X K D}
    (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X) (codeOf : X → Option C)
    {M : C → InnerMetric S X K V} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) :
    ReadsOnly (RefersAfter cs start codeOf) (innerStep cs start codeOf M) := by
  intro c q q' h
  refine linValue_congr_moves (hG c) _ (hσ c) _ _ _ fun m hm hr => congrArg _ ?_
  cases hc : codeOf m.dst with
  | none => rfl
  | some c' =>
    exact congrArg some (h c' ⟨m.dst, Relation.TransGen.tail' hr ⟨m, hm, rfl, rfl⟩, hc⟩)

/-! ### Well nested codes -/

/-- **existence and uniqueness of the inner values** for well nested codes.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `hW`: the codes are well nested along the references after the start
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only

The result is that exactly one `q` satisfies `q c = innerStep cs start codeOf M c q` at every
code. -/
theorem innerValue_existsUnique [Semiring K] [AddCommMonoid V] [Module K V]
    {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw) {start : C → X}
    {codeOf : X → Option C} (hW : WellNested (RefersAfter cs start codeOf))
    {M : C → InnerMetric S X K V} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) :
    ∃! q : C → V, ∀ c, q c = innerStep cs start codeOf M c q :=
  existsUnique_solution hW (innerStep_readsOnly hG start codeOf hσ)

/-- **every order that contains the references computes the inner values**: the result does not
depend on the order chosen, nor on the default values.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `lt`: an order on the codes
* `wf`: `lt` is well founded
* `hlt`: every code referred to after the start is below the code that refers to it
* `q`: the inner values
* `hq`: they solve `q c = innerStep cs start codeOf M c q`
* `bot`: the default values (any)

The result is `q = innerBelow wf (innerStep cs start codeOf M) bot`. -/
theorem innerValue_eq_innerBelow [Semiring K] [AddCommMonoid V] [Module K V]
    {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw) {start : C → X}
    {codeOf : X → Option C} {M : C → InnerMetric S X K V}
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) {lt : C → C → Prop} (wf : WellFounded lt)
    (hlt : ∀ c c', RefersAfter cs start codeOf c c' → lt c' c) {q : C → V}
    (hq : ∀ c, q c = innerStep cs start codeOf M c q) (bot : C → V) :
    q = innerBelow wf (innerStep cs start codeOf M) bot :=
  solution_unique ((wellNested_iff_exists_order _).2 ⟨lt, wf, hlt⟩)
    (innerStep_readsOnly hG start codeOf hσ) hq
    (innerBelow_eq wf hlt (innerStep_readsOnly hG start codeOf hσ) bot)

/-- **the evaluation cut off at a finite nesting depth is exact**: with more levels than the
nesting depth of `c`, it does not matter by what the models nested deeper are replaced.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `q`: the inner values
* `hq`: they solve `q c = innerStep cs start codeOf M c q`
* `n`: a bound on the nesting depth
* `c`: the code
* `h`: the nesting depth of `c` is at most `n`
* `k`: the number of levels that are evaluated
* `hk`: `n < k`
* `bot`: what replaces the models nested deeper than `k` levels

The result is `rankRec (innerStep cs start codeOf M) bot k c = q c`. -/
theorem innerValue_cut [Semiring K] [AddCommMonoid V] [Module K V] {cs : CodeSpec C S X K D}
    (hG : ∀ c, (cs.mean c).RankLaw) {start : C → X} {codeOf : X → Option C}
    {M : C → InnerMetric S X K V} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) {q : C → V}
    (hq : ∀ c, q c = innerStep cs start codeOf M c q) {n : ℕ} {c : C}
    (h : NestLE (RefersAfter cs start codeOf) n c) {k : ℕ} (hk : n < k) (bot : C → V) :
    rankRec (innerStep cs start codeOf M) bot k c = q c :=
  rankRec_eq_of_nestLE (innerStep_readsOnly hG start codeOf hσ) hq bot n c h k hk

/-- **for well nested codes some finite depth is enough for every code**, since a code refers to
finitely many codes.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `hW`: the codes are well nested along the references after the start
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `q`: the inner values
* `hq`: they solve `q c = innerStep cs start codeOf M c q`
* `c`: the code

The result is a number `n` such that every evaluation cut off after more than `n` levels gives
`q c`, whatever the default. -/
theorem innerValue_cut_exists [Semiring K] [AddCommMonoid V] [Module K V]
    {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw) {start : C → X}
    {codeOf : X → Option C} (hW : WellNested (RefersAfter cs start codeOf))
    {M : C → InnerMetric S X K V} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) {q : C → V}
    (hq : ∀ c, q c = innerStep cs start codeOf M c q) (c : C) :
    ∃ n, ∀ k, n < k → ∀ bot, rankRec (innerStep cs start codeOf M) bot k c = q c := by
  obtain ⟨n, hn⟩ := (wellNested_iff_nestLE_refersAfter hG start codeOf).1 hW c
  exact ⟨n, fun k hk bot => innerValue_cut hG hσ hq hn hk bot⟩

/-! ### A model that contains itself, read where it is held -/

/-- **an inner value read where a move lands is a further factor on the continuation**: if the
contribution adds `lam m` times the value of the landing state itself, the factor of the move
grows from `κ m` to `κ m + lam m`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `hG`: `G` satisfies the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `g`: the contribution of each move apart from the inner value
* `lam`: the weight of the inner value in the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value
* `x`: the state

The result is: with `u` the linear value of `g` with the factor `κ + lam`, the linear value of
`g m + lam m • u m.dst` with the factor `κ` is `u`. -/
theorem linValue_absorb [Semiring K] [AddCommMonoid V] [Module K V] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (w : Move S X → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (g : Move S X → V) (lam κ : Move S X → K) (cont : X → V) (x : X) :
    G.linValue w σ (fun m => g m + lam m • G.linValue w σ g (fun m => κ m + lam m) cont m.dst) κ
      cont x = G.linValue w σ g (fun m => κ m + lam m) cont x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.linValue_eq hG w σ hσ, G.linValue_eq hG w σ hσ g]
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    obtain ⟨hs, hm, -⟩ := G.moveLawAt_charges hσ ⟨p.2, hp, hp0⟩
    have hlt : G.rank p.1.dst < n := by rw [← hn, ← hs]; exact hG _ hm
    rw [ih _ hlt p.1.dst rfl, add_smul, add_assoc, add_comm (lam p.1 • _)]

/-- **the value of a model that contains itself, read where it is held, is an ordinary linear
value**: for codes with one common meaning in which every state holds a code, and contributions
`g m + lam m • (inner value)`, the inner value adds `lam` to the factor on the continuation.

This is one of two readings of a model that contains itself.  Here the inner model starts in the
state that holds its code, with the horizon left there, so it is nested in finitely many levels.
The other starts it at the start state of the code again; that is the fixed-point construction of
`SafeAgents/Mind/CodeFixedPoint.lean`, a different quantity.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `C`, `V`: the codes and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the common meaning of the codes
* `hG`: `G` satisfies the rank law
* `codeOf`: the code held in each state
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `g`: the contribution of each move apart from the inner value
* `lam`: the weight of the inner value
* `κ`: the factor of each move
* `cont`: the continuation value
* `q`: the values of the pairs of a code and a state
* `hq`: they solve the equation of the inner values for the pairs
* `c`, `x`: the code and the state

The result is `q (c, x) = G.linValue w σ g (κ + lam) cont x`. -/
theorem atState_eq_linValue [Semiring K] [AddCommMonoid V] [Module K V]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (codeOf : X → C) (w : Move S X → K)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (g : Move S X → V) (lam κ : Move S X → K)
    (cont : X → V) {q : C × X → V}
    (hq : ∀ p, q p = innerStep (CodeSpec.atState ⟨fun _ : C => G⟩) Prod.snd
      (heldAt fun x => some (codeOf x))
      (fun _ => ⟨w, σ, fun m v => g m + lam m • v.getD 0, κ, cont⟩) p q) (c : C) (x : X) :
    q (c, x) = G.linValue w σ g (fun m => κ m + lam m) cont x := by
  have hW : WellNested (RefersAfter (CodeSpec.atState (⟨fun _ => G⟩ : CodeSpec C S X K D))
      Prod.snd (heldAt fun x => some (codeOf x))) :=
    wellNested_atState (fun _ => hG) fun _ _ _ _ => le_rfl
  have hu : ∀ p : C × X, (fun p : C × X => G.linValue w σ g (fun m => κ m + lam m) cont p.2) p
      = innerStep (CodeSpec.atState ⟨fun _ : C => G⟩) Prod.snd (heldAt fun x => some (codeOf x))
        (fun _ => ⟨w, σ, fun m v => g m + lam m • v.getD 0, κ, cont⟩) p
        fun p => G.linValue w σ g (fun m => κ m + lam m) cont p.2 :=
    fun p => (linValue_absorb hG w hσ g lam κ cont p.2).symm
  exact congrFun (solution_unique hW (innerStep_readsOnly (fun _ => hG) _ _ fun _ => hσ) hq hu)
    (c, x)

end Mind
end SafeAgents

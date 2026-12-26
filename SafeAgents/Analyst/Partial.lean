import SafeAgents.Mind.BeliefPath
import SafeAgents.Mind.BeliefFactor
import SafeAgents.Analyst.MisspecCount

/-!
# Interpretation maps that fit on a part of the states (plan task 8.2)

An AI player's model may be about a part of reality only: its interpretation map commutes with the
dynamics at the states of a set `U`, and outside `U` nothing is known.  Then the model's value is
wrong by at most the range of the metric times the probability that play leaves `U`.

* `EventGameForm.leave`: this probability, as a linear metric of reality; it is the mass of the
  histories that visit a state outside `U` (`leave_eq_pathLaw`).
* `linValue_error_le_leave`: the bound for a linear metric with scalar values, `n η + R p`: at most
  `n` events to go, a failure of at most `η` per event within `U` (on the values of the model),
  values that differ by at most `R` outside `U`, and the probability `p` of leaving `U`.
* `InterpMap.ComparableOn.gac_error_le`: a capability, `n ε + p` with a tolerance `ε` within `U`;
  `InterpMap.ComparableOn.gac_error_le_leave`: `p` alone if the map commutes within `U`.
* `EventGameForm.capCount_sub_le`: from the capabilities to the power count.

`Trial/Analyst/SeveralEx.lean` attains the bound.  `S`, `X`, `K`, `D` always name the signature, the
states, the scalars and the laws of waiting times.
-/

namespace SafeAgents

/-- a pointwise bound for the absolute value passes to the expectation

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hd`, `h`: `d.NonNeg`; `∀ (a : α), d.Charges a → |g a| ≤ c a`
* `K`, `α`: the scalars, a linearly ordered field, and the points
* `d`: the law, with `hd`: its weights are not negative
* `g`, `c`: the function and the bound, with `h`: `|g a| ≤ c a` at every charged point

The result is `|d.expect g| ≤ d.expect c`. -/
theorem FinDist.abs_expect_le {K α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : FinDist K α} (hd : d.NonNeg) {g c : α → K} (h : ∀ a, d.Charges a → |g a| ≤ c a) :
    |d.expect g| ≤ d.expect c := by
  have h1 := FinDist.expect_mono_charges hd fun a ha => (abs_le.1 (h a ha)).2
  have h2 := FinDist.expect_mono_charges (f := fun a => (-1 : K) • g a) (g := c) hd fun a ha => by
    rw [smul_eq_mul]; linarith [(abs_le.1 (h a ha)).1]
  rw [Mind.FD.expect_smul_fun, smul_eq_mul] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the probability that play leaves a set**: the linear metric that collects 1 at the first
landing outside `U` and nothing before; it is read at states of `U`.

* `S`, `X`, `K`, `D`, `[Semiring K]`: as in the header, with the arithmetic of the scalars
* `G`, `σ`: reality and the policy in force
* `U`: the set of states at which the model fits

The result is a function of the state. -/
noncomputable def leave [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (U : X → Bool) : X → K :=
  G.linValue (fun _ => 1) σ (fun m => if U m.dst then 0 else 1) (fun m => if U m.dst then 1 else 0)
    fun _ => 0

/-- one step of `leave`

* `hG`, `hσ`: `G.RankLaw`; `σ.OnMenu G`
* `S`, `X`, `K`, `D`, `[Semiring K]`, `G`, `σ`, `U`: as in `leave`, with `hG`, `hσ`: the rank law
  and a policy on the menus
* `x`: the state

The result is the expectation of 1 at a landing outside `U` and of `leave` at one inside. -/
theorem leave_eq [Semiring K] {G : EventGameForm S X K D} {σ : StatePolicy S X K} (hG : G.RankLaw)
    (hσ : σ.OnMenu G) (U : X → Bool) (x : X) :
    G.leave σ U x = (G.moveLaw σ x).expect fun m => if U m.dst then G.leave σ U m.dst else 1 := by
  rw [leave, G.linValue_eq hG _ _ hσ]
  simp only [moveLawAt, FinDist.expect_reweight, one_smul, ite_self, zero_add]
  refine congrArg _ (funext fun m => ?_)
  cases U m.dst <;> simp

/-- **the meaning of `leave`**: the mass of the histories that land outside `U` at least once.

* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `U`: as in `leave`, with ordered scalars and `[WaitWF D]`
* `hG`, `hσ`: a well-formed model and a policy at its draws
* `x`: the state at the start

The result is an equality in `K`. -/
theorem leave_eq_pathLaw [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} {σ : StatePolicy S X K} (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (U : X → Bool) (x : X) :
    G.leave σ U x = ((G.pathLawFrom σ x).filter fun h => h.any fun m => !U m.dst).mass := by
  have key : ∀ n x, G.rank x ≤ n →
      ((G.pathLaw σ n x).filter fun h => h.any fun m => !U m.dst).mass = G.leave σ U x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rcases Mind.pathLaw_cases G σ hG.rank_lt 0 x hx with ⟨h, h0⟩ | ⟨k, hk, -⟩
      · rw [h, Mind.FD.mass_filter_pure, leave_eq hG.rank_lt hσ.onMenu,
          Mind.expect_moveLaw_eq_zero G σ hσ.onMenu x _ fun m hm hs => absurd hs (h0 m hm)]
        rfl
      · omega
    | succ n ih =>
      intro x hx
      rcases Mind.pathLaw_cases G σ hG.rank_lt (n + 1) x hx with ⟨h, h0⟩ | ⟨-, -, ht⟩
      · rw [h, Mind.FD.mass_filter_pure, leave_eq hG.rank_lt hσ.onMenu,
          Mind.expect_moveLaw_eq_zero G σ hσ.onMenu x _ fun m hm hs => absurd hs (h0 m hm)]
        rfl
      · rw [Mind.pathLaw_filter_mass_succ G σ n x ht, leave_eq hG.rank_lt hσ.onMenu]
        refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
        obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ.onMenu ⟨q.2, hq, hq0⟩
        have hlt := hG.rank_lt _ hm
        rw [hs] at hlt
        cases hU : U q.1.dst with
        | true => simpa [hU] using ih q.1.dst (by omega)
        | false =>
          have := (G.pathLaw_isProb hG σ hσ n q.1.dst).2
          simpa [hU, FinDist.filter] using this
  exact (key _ x le_rfl).symm

/-- if every event is a waypoint, `leave` is the capability of the goal "outside `U`", so that the
tables of the library compute it

* `hwp`, `hx`: `∀ (e : S.E) (y : X), G.wp e y = true`; `U x = true`
* `S`, `X`, `K`, `D`, `[Semiring K]`, `G`, `σ`, `U`: as in `leave`, with `hwp`: every event is a
  waypoint
* `x`: the state, with `hx`: it lies in `U`

The result is an equality in `K`. -/
theorem leave_eq_gac [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (U : X → Bool) (hwp : ∀ e y, G.wp e y = true) {x : X} (hx : U x = true) :
    G.leave σ U x = G.gac (fun _ => 1) σ (fun y => !U y) (fun _ => 0) x := by
  have h1 : (fun m : Move S X => if G.hit (fun y => !U y) m then (1 : K) else 0)
      = fun m => if U m.dst then 0 else 1 := funext fun m => by
    cases h : U m.dst <;> simp [hit, hwp, h]
  have h2 : (fun m : Move S X => if G.hit (fun y => !U y) m then (0 : K) else 1)
      = fun m => if U m.dst then 1 else 0 := funext fun m => by
    cases h : U m.dst <;> simp [hit, hwp, h]
  unfold leave gac gacBelow
  rw [h1, h2]
  simp [hx]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the bound for a linear metric whose model fits on a part of the states**.  The model enters
through its values `f` only; nothing else is asked of it.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `hu`, `hη`, `hx`: `∀ (m : Move S X), G.IsMove m → 0 ≤ w m * κ m ∧ w m * κ m ≤ 1`; `0 ≤ η`; `U x =
  true`
* `S`, `X`, `K`, `D`, `X'`: as in the header; `X'`: the states of the model
* `G`, `σ`, `hG`, `hσ`: reality, well formed, and a policy at its draws
* `w`, `κ`, `cm`, `cont`: the weights, the factors of continuation, the values collected at the
  moves and the boundary values, with `hu`: `w κ` lies in `[0, 1]` at every move
* `p`, `f`: the map to the states of the model, and the values that the model gives
* `U`: the set of states at which the model fits
* `η`, `R`: the two numbers, with `hη`: `η` is not negative
* `hterm`: at terminal states of `U` the model has the boundary value
* `hin`: at the other states of `U`, one step of reality on the model's own values fails by `η`
* `hout`: outside `U` the values differ by at most `R`, for example the range of the metric
* `x`: the state, with `hx`: it lies in `U`

The result is the bound `rank x * η + R * leave x`. -/
theorem linValue_error_le_leave [WaitWF D] {X' : Type} {G : EventGameForm S X K D}
    {σ : StatePolicy S X K} (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w κ cm : Move S X → K}
    {cont : X → K} (hu : ∀ m, G.IsMove m → 0 ≤ w m * κ m ∧ w m * κ m ≤ 1) (p : X → X')
    (f : X' → K) (U : X → Bool) {η R : K} (hη : 0 ≤ η)
    (hterm : ∀ x, U x = true → G.isTerminal x = true → f (p x) = cont x)
    (hin : ∀ x, U x = true → G.isTerminal x = false →
      |f (p x) - (G.moveLaw σ x).expect fun m => w m * (cm m + κ m * f (p m.dst))| ≤ η)
    (hout : ∀ x, U x = false → |f (p x) - G.linValue w σ cm κ cont x| ≤ R) (x : X)
    (hx : U x = true) :
    |f (p x) - G.linValue w σ cm κ cont x| ≤ G.rank x * η + R * G.leave σ U x := by
  suffices key : ∀ n x, G.rank x = n → U x = true →
      |f (p x) - G.linValue w σ cm κ cont x| ≤ G.rank x * η + R * G.leave σ U x from
    key _ x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
    · have h0 : ∀ m, G.IsMove m → m.src ≠ x := Mind.src_ne_of_isTerminal G ht
      rw [G.linValue_eq hG.rank_lt _ _ hσ.onMenu, leave_eq hG.rank_lt hσ.onMenu,
        Mind.expect_moveLaw_eq_zero G σ hσ.onMenu x _ fun m hm hs => absurd hs (h0 m hm)]
      simp only [moveLawAt, FinDist.expect_reweight]
      rw [Mind.expect_moveLaw_eq_zero G σ hσ.onMenu x _ fun m hm hs => absurd hs (h0 m hm)]
      simpa [ht, hterm x hx ht] using mul_nonneg (Nat.cast_nonneg (G.rank x)) hη
    · have hP := G.moveLaw_isProb hG hσ ht
      have e1 : (G.moveLaw σ x).expect (fun m => w m * (cm m + κ m * f (p m.dst)))
          - G.linValue w σ cm κ cont x = (G.moveLaw σ x).expect fun m =>
            w m * κ m * (f (p m.dst) - G.linValue w σ cm κ cont m.dst) := by
        rw [G.linValue_eq hG.rank_lt _ _ hσ.onMenu]
        simp only [moveLawAt, FinDist.expect_reweight, ht, Bool.false_eq_true, ↓reduceIte,
          zero_add, smul_eq_mul]
        rw [sub_eq_iff_eq_add, ← FinDist.expect_add_fun]
        exact congrArg _ (funext fun m => by ring)
      have e2 := FinDist.abs_expect_le hP.1 (g := fun m =>
          w m * κ m * (f (p m.dst) - G.linValue w σ cm κ cont m.dst))
        (c := fun m => R * (if U m.dst then G.leave σ U m.dst else 1) + (G.rank x - 1) * η)
        fun m hm => by
          obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
          have hlt := hG.rank_lt m hmv
          rw [hs] at hlt
          have hrk : (G.rank m.dst : K) ≤ G.rank x - 1 := by
            rw [le_sub_iff_add_le]; exact_mod_cast hlt
          have h1 : |f (p m.dst) - G.linValue w σ cm κ cont m.dst|
              ≤ R * (if U m.dst then G.leave σ U m.dst else 1) + (G.rank x - 1) * η := by
            have h2 := mul_le_mul_of_nonneg_right hrk hη
            cases hU : U m.dst with
            | true =>
              have := ih _ (by omega) m.dst rfl hU
              simp only [↓reduceIte]
              linarith
            | false =>
              have h3 := mul_nonneg (Nat.cast_nonneg (α := K) (G.rank m.dst)) hη
              have := hout m.dst hU
              simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
              linarith
          rw [abs_mul, abs_of_nonneg (hu m hmv).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hu m hmv).2).trans h1
      rw [FinDist.expect_add_const hP.2] at e2
      have e3 : (G.moveLaw σ x).expect
          (fun m => R * (if U m.dst then G.leave σ U m.dst else 1)) = R * G.leave σ U x := by
        rw [leave_eq hG.rank_lt hσ.onMenu U x]
        exact Mind.FD.expect_smul_fun _ R _
      have h4 := hin x hx ht
      have h5 := abs_sub_le (f (p x))
        ((G.moveLaw σ x).expect fun m => w m * (cm m + κ m * f (p m.dst)))
        (G.linValue w σ cm κ cont x)
      rw [e1] at h5
      rw [e3] at e2
      linarith

/-- **from capabilities to the power count**: if every capability is wrong by at most `b`, the
power count of `N` goals with the exponent `ζ` is wrong by at most `N (1 - (1 - b)^ζ)`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hu`, `hv`, `h`, `hb`: `∀ (g : Γ), 0 ≤ u g ∧ u g ≤ 1`; `∀ (g : Γ), 0 ≤ v g ∧ v g ≤ 1`; `∀ (g : Γ),
  |u g - v g| ≤ b`; `b ≤ 1`
* `K`, `Γ`: the scalars, a linearly ordered field, and the goal labels
* `u`, `v`: the capabilities in the model and in reality, with `hu`, `hv`: in `[0, 1]`
* `b`: the bound, with `h`: it holds for every goal, and `hb`: it is at most 1
* `ζ`, `gs`: the exponent and the list of goals

The result is a bound for the distance of the sums of the `ζ`-th powers. -/
theorem capCount_sub_le {K Γ : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : Γ → K} (hu : ∀ g, 0 ≤ u g ∧ u g ≤ 1) (hv : ∀ g, 0 ≤ v g ∧ v g ≤ 1) {b : K}
    (h : ∀ g, |u g - v g| ≤ b) (hb : b ≤ 1) (ζ : ℕ) (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum|
      ≤ gs.length * (1 - (1 - b) ^ ζ) := by
  refine abs_sum_map_sub_le (fun g => ?_) gs
  have hg := abs_le.1 (h g)
  rcases le_total (v g) (u g) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hv g).1 hle ζ))]
    exact pow_sub_pow_le_errBound (hv g).1 hle (hu g).2 (by linarith) hb ζ
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hu g).1 hle ζ))]
    exact pow_sub_pow_le_errBound (hu g).1 hle (hv g).2 (by linarith) hb ζ

end EventGameForm

namespace InterpMap

variable {S S' : GameSig} {X X' K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D]

/-- **the model fits on the states of `U` up to `ε`**: at these states the terminal flags agree,
and one move of reality from there has the weights and waypoint flags of the model and a law that
is `ε`-near.  Of the other states nothing is said.  With `ε = 0` the map commutes within `U`.

* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: `K` is a field; `K` is linearly ordered; the laws of
  waits of `D`
* `ε`: a number
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states of reality and of the model, the
  scalars, a linearly ordered field, and the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `w`: reality, the policy in force and the weights
* `G'`, `σ'`, `w'`: the model, the believed policy and the weights
* `U`: the set of states; `ε`: the tolerance per event

The result is a proposition, the conjunction of the fields. -/
structure ComparableOn (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (w : Move S X → K) (G' : EventGameForm S' X' K D)
    (σ' : StatePolicy S' X' K) (w' : Move S' X' → K) (U : X → Bool) (ε : K) : Prop where
  /-- reality is well formed (parameters: those of `ComparableOn`) -/
  wf : G.WF
  /-- the model is well formed (parameters: those of `ComparableOn`) -/
  wf' : G'.WF
  /-- the policy in force is a policy of reality (parameters: those of `ComparableOn`) -/
  pol : σ.IsPolicyAtDraws G
  /-- the believed policy is one of the model (parameters: those of `ComparableOn`) -/
  pol' : σ'.IsPolicyAtDraws G'
  /-- the weights of reality lie in `[0, 1]` (parameters: those of `ComparableOn`) -/
  unit : G.UnitWeight w
  /-- the weights of the model lie in `[0, 1]` (parameters: those of `ComparableOn`) -/
  unit' : G'.UnitWeight w'
  /-- the terminal flags agree on `U`; `x`: the state of reality -/
  term : ∀ x, U x = true → G'.isTerminal (φ.st x) = G.isTerminal x
  /-- the waypoint flags agree for moves from `U`; `m`: the move of reality -/
  wp : ∀ m, G.IsMove m → U m.src = true → G'.wp (φ.E m.e) (φ.st m.y) = G.wp m.e m.y
  /-- the weights agree for moves from `U`; `m`: the move of reality -/
  weight : ∀ m, G.IsMove m → U m.src = true → w' (φ.move m) = w m
  /-- on `U` one move is near; `x`: the state of reality -/
  near : ∀ x, U x = true → G.isTerminal x = false →
    FinDist.Near ε ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x))

namespace ComparableOn

variable {φ : InterpMap S S' X X'} {G : EventGameForm S X K D} {σ : StatePolicy S X K}
  {w : Move S X → K} {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}
  {w' : Move S' X' → K} {U : X → Bool} {ε : K}

/-- **the bound for a capability whose model fits on a part of the states**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `h`, `hε`, `hc`, `hc'`: `φ.ComparableOn G σ w G' σ' w' U ε`; `0 ≤ ε`; `∀ (x : X), 0 ≤ cont x ∧
  cont x ≤ 1`; `∀ (x : X'), 0 ≤ cont' x ∧ cont' x ≤ 1`
* `hcc`, `hx`: `∀ (x : X), U x = true → cont' (φ.st x) = cont x`; `U x = true`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `σ`, `w`, `G'`, `σ'`, `w'`, `U`, `ε`: as in
  `ComparableOn`, with `h`: the model fits on `U` up to `ε`, and `hε`: `ε` is not negative
* `g`: the goal, a set of states of the model
* `cont`, `cont'`: the values at terminal states of reality and of the model, with `hc`, `hc'`: in
  `[0, 1]`, and `hcc`: they agree on `U`
* `x`: the state of reality, with `hx`: it lies in `U`

The result is the bound `rank x * ε + leave x`. -/
theorem gac_error_le (h : φ.ComparableOn G σ w G' σ' w' U ε) (hε : 0 ≤ ε) (g : X' → Bool)
    {cont : X → K} {cont' : X' → K} (hc : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    (hc' : ∀ x, 0 ≤ cont' x ∧ cont' x ≤ 1) (hcc : ∀ x, U x = true → cont' (φ.st x) = cont x)
    (x : X) (hx : U x = true) :
    |G'.gac w' σ' g cont' (φ.st x) - G.gac w σ (g ∘ φ.st) cont x|
      ≤ G.rank x * ε + G.leave σ U x := by
  have hb : ∀ x, 0 ≤ G.gacBelow w σ (g ∘ φ.st) cont x ∧ G.gacBelow w σ (g ∘ φ.st) cont x ≤ 1 :=
    fun x => G.gacBelow_mem_unit h.wf h.pol h.unit _ hc _ x (Nat.lt_succ_self _)
  have hb' : ∀ x, 0 ≤ G'.gacBelow w' σ' g cont' x ∧ G'.gacBelow w' σ' g cont' x ≤ 1 :=
    fun x => G'.gacBelow_mem_unit h.wf' h.pol' h.unit' _ hc' _ x (Nat.lt_succ_self _)
  have hprod : ∀ {a b : K}, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 :=
    fun ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have hu' : ∀ m, G'.IsMove m →
      0 ≤ w' m * (if G'.hit g m then 1 else G'.gacBelow w' σ' g cont' m.dst) ∧
        w' m * (if G'.hit g m then 1 else G'.gacBelow w' σ' g cont' m.dst) ≤ 1 := fun m hm =>
    hprod (h.unit' m hm) (by split_ifs; exacts [⟨zero_le_one, le_rfl⟩, hb' _])
  have key := EventGameForm.linValue_error_le_leave (R := 1) h.wf h.pol
    (cm := fun m => if G.hit (g ∘ φ.st) m then 1 else 0)
    (κ := fun m => if G.hit (g ∘ φ.st) m then 0 else 1) (w := w) (cont := cont)
    (fun m hm => hprod (h.unit m hm) (by split_ifs <;> simp)) φ.st
    (G'.gacBelow w' σ' g cont') U hε
    (fun x hx ht => by
      rw [G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x hx).trans ht),
        hcc x hx])
    (fun x hx ht => ?_)
    (fun x _ => by
      change |G'.gacBelow w' σ' g cont' (φ.st x) - G.gacBelow w σ (g ∘ φ.st) cont x| ≤ 1
      exact abs_le.2 ⟨by linarith [(hb' (φ.st x)).1, (hb x).2],
        by linarith [(hb' (φ.st x)).2, (hb x).1]⟩) x hx
  · unfold EventGameForm.gac
    rw [one_mul] at key
    change |G'.gacBelow w' σ' g cont' (φ.st x) - G.gacBelow w σ (g ∘ φ.st) cont x| ≤ _ at key
    cases hg : g (φ.st x) with
    | true => simpa [hg] using (abs_nonneg _).trans key
    | false => simpa [hg] using key
  · have ht' : G'.isTerminal (φ.st x) = false := (h.term x hx).trans ht
    rw [G'.gacBelow_of_not_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ht']
    have hstep : ∀ m, (G.moveLaw σ x).Charges m →
        w' (φ.move m) * (if G'.hit g (φ.move m) then 1
          else G'.gacBelow w' σ' g cont' (φ.move m).dst)
        = w m * ((if G.hit (g ∘ φ.st) m then 1 else 0)
          + (if G.hit (g ∘ φ.st) m then 0 else 1) * G'.gacBelow w' σ' g cont' (φ.st m.dst)) :=
      fun m hm => by
        obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges h.pol.onMenu hm
        have hh : G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m := by
          change (G'.wp (φ.E m.e) (φ.st m.y) && _) = _
          rw [h.wp m hmv (hs ▸ hx)]
          rfl
        rw [h.weight m hmv (hs ▸ hx), hh]
        split_ifs <;> simp [InterpMap.move, Move.map]
    have hn := near_step φ.move (G.moveLaw_isProb h.wf h.pol ht)
      (G'.moveLaw_isProb h.wf' h.pol' ht') (h.near x hx ht) zero_le_one
      (u := fun m => w m * ((if G.hit (g ∘ φ.st) m then 1 else 0)
          + (if G.hit (g ∘ φ.st) m then 0 else 1) * G'.gacBelow w' σ' g cont' (φ.st m.dst)))
      (u' := fun m => w' m * if G'.hit g m then 1 else G'.gacBelow w' σ' g cont' m.dst)
      (fun m hm => hprod (h.unit m (G.moveLaw_charges h.pol.onMenu hm).2.1)
        (by split_ifs <;> simp [hb' (φ.st m.dst)]))
      (fun m hm => hu' m (G'.moveLaw_charges h.pol'.onMenu hm).2.1)
      (fun m hm => by simp only [hstep m hm, sub_self, abs_zero, le_refl])
    simpa using hn

/-- **the bound if the map commutes at the states of `U`**: the capability is wrong by at most the
probability that play leaves `U`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `h`: `φ.ComparableOn G σ w G' σ' w' U 0`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `σ`, `w`, `G'`, `σ'`, `w'`, `U`: as in `ComparableOn`,
  with `h`: the model fits on `U` with the tolerance 0
* `g`, `cont`, `cont'`, `hc`, `hc'`, `hcc`, `x`, `hx`: as in `gac_error_le`

The result is the bound `leave x`. -/
theorem gac_error_le_leave (h : φ.ComparableOn G σ w G' σ' w' U 0) (g : X' → Bool)
    {cont : X → K} {cont' : X' → K} (hc : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    (hc' : ∀ x, 0 ≤ cont' x ∧ cont' x ≤ 1) (hcc : ∀ x, U x = true → cont' (φ.st x) = cont x)
    (x : X) (hx : U x = true) :
    |G'.gac w' σ' g cont' (φ.st x) - G.gac w σ (g ∘ φ.st) cont x| ≤ G.leave σ U x := by
  simpa using h.gac_error_le le_rfl g hc hc' hcc x hx

end ComparableOn
end InterpMap
end SafeAgents

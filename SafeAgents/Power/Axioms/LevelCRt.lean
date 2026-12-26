import SafeAgents.Power.Axioms.LevelCEndSat

/-!
# Level C: the law of the hitting time split at the first event

The law of the hitting time from a start state outside the goal, split at the first move that
ends an event (`EventGameForm.levelCRt_split_next`): the hitting time from `u` is the duration
`d` of the event from `u` plus the hitting time from the landing state of that move, and `none`
for a history without such a move, which `nextLaw` reads as staying at `u`.  In a formula, for
every integrand `f` on `Option` of the times,
`E_{L_u}[f] = E_{y ∼ nextLaw u}[if y = u then f none else E_{L_y}[f (· + d)]]`, with `L_u` the
law of the hitting time from `u`.  It is stated on an event game form with times in any additive
group, and read on the timed part of the SemiMarkov domain (`TimedSit.levelCRt_split`) and on the
Tick domain (`TickSit.levelCRt_split`).

Two consequences, also where the event from `u` may end at a terminal state that is not a start
state: at a state whose next start state is `v` for sure (the relation of a sure wait) the law of
the hitting time is that from `v` shifted by `d` (`levelCRt_sureWait`), and at a state whose next
start state is `v` with `p` and a terminal state outside the goal with `1 − p`, by an event of
duration 0 (the relation of a risk of failure), it is `p` times that from `v` and `1 − p` on
`none` (`levelCRt_failRisk`).  For the mean discount `E[e^{−ω τ}]` of the hitting time these give
the factors `e^{−ω d}` and `p` (`levelCRt_disc_sureWait`, `levelCRt_disc_failRisk`).  The claims
and verdicts of the selection of the level-C form that read them are in
`Trial/Power/LevelCSelection.lean`.
-/

namespace SafeAgents

/-- The mean of a constant under a probability is the constant.

* `K`, `α`, `V`: the scalars, the points and the values (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the scalars, a semiring with a partial order
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `c`: the constant

The result is `(d.expect fun _ => c) = c`. -/
theorem levelCRt_expect_const {K α V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [Module K V] {d : FinDist K α} (hd : d.IsProb) (c : V) : (d.expect fun _ => c) = c := by
  have h : (d.entries.map fun p => p.2 • c) = (d.entries.map Prod.snd).map (· • c) := by
    simp [List.map_map, Function.comp_def]
  rw [FinDist.expect, h, ← List.sum_smul]
  change d.mass • c = c
  rw [hd.2, one_smul]

/-- The mean under the measure with the single weight `w` at `a` is `w` times the value at `a`.

* `K`, `α`, `V`: the scalars, the points and the values (implicit)
* `[Semiring K]`: the scalars form a semiring
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `a`: the point
* `w`: the weight
* `f`: the integrand

The result is `Meas.expect (Finsupp.single a w) f = w • f a`. -/
theorem levelCRt_meas_expect_single {K α V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (a : α) (w : K) (f : α → V) : Meas.expect (Finsupp.single a w) f = w • f a :=
  Finsupp.sum_single_index (zero_smul K _)

namespace EventGameForm

variable {S : GameSig} {X K D A V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] [AddCommGroup A] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)

/-- **The path law does not depend on the fuel beyond the rank**, under a policy at the draws of
a well-formed form.

* `n`: the fuel
* `n'`: a natural number
* `x`: the start state
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
  (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`

The result is: for all fuels `n`, `n'` and every state `x` of rank at most `n` and `n'`,
`(G.pathLaw σ n x).toFinsupp = (G.pathLaw σ n' x).toFinsupp`. -/
theorem levelCRt_pathLaw_fuel (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) :
    ∀ n n' x, G.rank x ≤ n → G.rank x ≤ n' →
      (G.pathLaw σ n x).toFinsupp = (G.pathLaw σ n' x).toFinsupp := by
  have hterm : ∀ x, G.rank x = 0 → G.isTerminal x = true := by
    intro x h0
    by_contra ht
    obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ (by simpa using ht)
    have := hG.rank_lt m hm
    rw [hs] at this
    omega
  intro n
  induction n with
  | zero =>
    intro n' x h0 _
    have ht := hterm x (by omega)
    cases n' with
    | zero => rfl
    | succ k => simp [pathLaw, ht]
  | succ k ih =>
    intro n' x hn hn'
    cases n' with
    | zero =>
      have ht := hterm x (by omega)
      simp [pathLaw, ht]
    | succ k' =>
      simp only [pathLaw]
      split_ifs with ht
      · rfl
      · apply FinDist.toFinsupp_bind_congr
        intro m hm
        obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
        have hr := hG.rank_lt m hmv
        rw [hs] at hr
        rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, ih k' m.dst (by omega) (by omega)]

/-- **A mean under the path law with fuel at least the rank** is that under the path law from
the state.

* `S`, `X`, `K`, `D`, `V`: the signature, the states, the scalars, the laws of waiting times and
  the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `n`: the fuel (implicit)
* `x`: the start state (implicit)
* `hn`: the rank of `x` is at most `n`
* `F`: the integrand on the histories

The result is `(G.pathLaw σ n x).expect F = (G.pathLawFrom σ x).expect F`. -/
theorem levelCRt_expect_fuel (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {n : ℕ} {x : X} (hn : G.rank x ≤ n) (F : List (Move S X) → V) :
    (G.pathLaw σ n x).expect F = (G.pathLawFrom σ x).expect F := by
  rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
    G.levelCRt_pathLaw_fuel hG hσ n (G.rank x) x hn le_rfl, pathLawFrom]

omit [IsStrictOrderedRing K] in
/-- Along a history every move lands at a state of lower rank than the state the history starts
from.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
  (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: `G` is well formed
* `u`: the start state (implicit)
* `hist`: the history (implicit)

The result is: if `hist` is a history from `u`, then `G.rank m.dst < G.rank u` for every move `m`
of `hist`. -/
theorem levelCRt_rank_lt (hG : G.WF) :
    ∀ {u : X} {hist : List (Move S X)}, G.IsHistory u hist → ∀ m ∈ hist, G.rank m.dst < G.rank u
  | _, [], _ => fun m hm => absurd hm List.not_mem_nil
  | _, m' :: rest, ⟨hs, hmv, hrest⟩ => fun m hm => by
    have h1 := hG.rank_lt m' hmv
    rw [hs] at h1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact (levelCRt_rank_lt hG hrest m hm).trans h1

/-- **The split of the hitting time at the first move that ends an event**, for every fuel: from
a state `v` inside the first event of a start state of time `t₀` (time `t₀`, every draw with the
event time `t₀ + d`), the mean of `f` at the hitting time counted from `t₀`, over the start
states after `v`, is the mean, over the first move that ends an event, of the mean of `f` at `d`
plus the hitting time from its landing state, and `f none` for a history without such a move.

* `n`: the fuel
* `v`: a state
* `S`, `X`, `K`, `D`, `A`, `V`: the signature, the states, the scalars, the laws of waiting times,
  the times and the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommGroup A]`: the times form an additive group
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `T`: the time at the states
* `τ`: the event times at the pre-event states
* `Tg`: the target
* `hsubT`: a move inside an event keeps the time
* `hland`: a move that ends an event lands at the event time of its pre-event state
* `hkeep`: along a move inside an event every draw at the landing state keeps the event time
* `t₀`: the time the hitting time is counted from
* `d`: the duration of the event
* `f`: the integrand on the hitting times

The result is: for every fuel `n` and state `v` of rank at most `n`, with `T v = t₀` and every
draw at `v` with the event time `t₀ + d`, the mean under `G.pathLaw σ n v` of
`f (((start states after v).find? Tg).map (T · − t₀))` equals the mean of
`((first move that ends an event).map Move.dst).elim (f none) Φ`, with
`Φ y = E_{G.pathLawFrom σ y}[f ((hitting time from y).map (· + d))]`. -/
theorem levelCRt_split (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (T τ : X → A) (Tg : X → Bool)
    (hsubT : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src)
    (hland : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst = τ m.y)
    (hkeep : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y)
    (t₀ d : A) (f : Option A → V) :
    ∀ n v, G.rank v ≤ n → T v = t₀ → (∀ p, (G.pre v).Charges p → τ p.2 = t₀ + d) →
      (G.pathLaw σ n v).expect (fun hist =>
        f ((((hist.filter fun m => G.wp m.e m.y).map Move.dst).find? Tg).map fun y => T y - t₀))
      = (G.pathLaw σ n v).expect (fun hist =>
        ((hist.find? fun m => G.wp m.e m.y).map Move.dst).elim (f none) fun y =>
          (G.pathLawFrom σ y).expect fun rest =>
            f ((((G.startSeq y rest).find? Tg).map fun w => T w - T y).map (· + d))) := by
  intro n
  induction n with
  | zero =>
    intro v _ _ _
    simp [pathLaw]
  | succ n ih =>
    intro v hv hTv hdv
    by_cases ht : G.isTerminal v = true
    · simp [pathLaw, ht]
    · simp only [pathLaw, ht, ↓reduceIte, Bool.false_eq_true, FinDist.expect_bind,
        FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
      have hr : G.rank m.1.dst ≤ n := by
        have := hG.rank_lt _ hmv
        rw [hs] at this
        omega
      have hpre : (G.pre v).Charges (m.1.e, m.1.y) := hs ▸ hmv.1
      by_cases hwp : G.wp m.1.e m.1.y = true
      · have hTd : T m.1.dst = t₀ + d := by rw [hland _ hmv hwp]; exact hdv _ hpre
        simp only [List.filter_cons, hwp, ↓reduceIte, List.map_cons,
          List.find?_cons, Option.map_some, Option.elim_some]
        rw [levelCRt_expect_const (G.pathLaw_isProb hG σ hσ n m.1.dst),
          G.levelCRt_expect_fuel hG hσ hr]
        refine FinDist.expect_congr _ _ _ fun rest _ _ => ?_
        rw [Option.map_map]
        congr 2
        funext w
        simp only [Function.comp_apply, hTd]
        abel
      · have hwp' : G.wp m.1.e m.1.y = false := by simpa using hwp
        simp only [List.filter_cons, hwp', Bool.false_eq_true, ↓reduceIte,
          List.find?_cons]
        refine ih m.1.dst hr (by rw [hsubT _ hmv hwp', hs, hTv]) fun p hp => ?_
        rw [hkeep _ hmv hwp' p hp]
        exact hdv _ hpre

variable [DecidableEq X]

/-- **The split of the hitting time at the first event, read with the next start state**: from a
start state `u` outside the target whose draws all have the duration `d`, the mean of `f` at the
hitting time is the mean, under the law of the next start state (the landing state of the first
move that ends an event, `u` itself if there is none), of `f none` at `u` and of the mean of `f`
at `d` plus the hitting time from every other state.

* `S`, `X`, `K`, `D`, `A`, `V`: the signature, the states, the scalars, the laws of waiting times,
  the times and the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommGroup A]`: the times form an additive group
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `[DecidableEq X]`: states can be compared
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `T`: the time at the states
* `τ`: the event times at the pre-event states
* `Tg`: the target
* `hsubT`: a move inside an event keeps the time
* `hland`: a move that ends an event lands at the event time of its pre-event state
* `hkeep`: along a move inside an event every draw at the landing state keeps the event time
* `u`: the start state (implicit)
* `hTu`: `u` is outside the target
* `d`: the duration of the event from `u` (implicit)
* `hdu`: every draw at `u` has the duration `d`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{y ∼ N_u}[if y = u then f none else E_{L_y}[f ((·).map (· + d))]]`,
with `L_y` the image of `G.pathLawFrom σ y` under the hitting time from `y` and `N_u` the image
of `G.pathLawFrom σ u` under the next start state. -/
theorem levelCRt_split_next (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (T τ : X → A) (Tg : X → Bool)
    (hsubT : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src)
    (hland : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst = τ m.y)
    (hkeep : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y)
    {u : X} (hTu : Tg u = false) {d : A} (hdu : ∀ p, (G.pre u).Charges p → τ p.2 - T u = d)
    (f : Option A → V) :
    (G.pathLawFrom σ u).expect (fun hist =>
        f (((G.startSeq u hist).find? Tg).map fun y => T y - T u)) =
      ((G.pathLawFrom σ u).map fun hist =>
          ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD u).expect fun y =>
        if y = u then f none else (G.pathLawFrom σ y).expect fun rest =>
          f ((((G.startSeq y rest).find? Tg).map fun w => T w - T y).map (· + d)) := by
  have h1 := G.levelCRt_split hG hσ T τ Tg hsubT hland hkeep (T u) d f (G.rank u) u le_rfl rfl
    (fun p hp => by rw [← hdu p hp]; abel)
  have hL : ∀ hist : List (Move S X), (G.startSeq u hist).find? Tg =
      ((hist.filter fun m => G.wp m.e m.y).map Move.dst).find? Tg := by
    intro hist
    simp [startSeq, hTu]
  rw [FinDist.expect_map]
  unfold pathLawFrom
  simp only [hL]
  rw [h1]
  refine FinDist.expect_congr _ _ _ fun hist hh hh0 => ?_
  have hhist := (G.pathLaw_sound hσ.onMenu _ u hist.1 ⟨hist.2, hh, hh0⟩).1
  cases hf : hist.1.find? (fun m => G.wp m.e m.y) with
  | none => simp
  | some m =>
    have hne : m.dst ≠ u := by
      have := G.levelCRt_rank_lt hG hhist m (List.mem_of_find?_eq_some hf)
      intro h
      rw [h] at this
      exact lt_irrefl _ this
    simp [hne, pathLawFrom]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq X] in
/-- **At a terminal state outside the target the target is not hit**: the mean of `f` at the
hitting time is `f none`.

* `S`, `X`, `K`, `D`, `A`, `V`: the signature, the states, the scalars, the laws of waiting times,
  the times and the values (implicit)
* `[Field K]`: the scalars form a field
* `[AddCommGroup A]`: the times form an additive group
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `σ`: the state policy (implicit)
* `T`: the time at the states
* `Tg`: the target
* `z`: the state (implicit)
* `hz`: `z` is terminal
* `hTz`: `z` is outside the target
* `f`: the integrand on the hitting times

The result is `E_{G.pathLawFrom σ z}[f (hitting time from z)] = f none`. -/
theorem levelCRt_hit_terminal {σ : StatePolicy S X K} (T : X → A) (Tg : X → Bool) {z : X}
    (hz : G.isTerminal z = true) (hTz : Tg z = false) (f : Option A → V) :
    (G.pathLawFrom σ z).expect (fun hist =>
        f (((G.startSeq z hist).find? Tg).map fun y => T y - T z)) = f none := by
  have h : G.pathLawFrom σ z = FinDist.pure [] := by
    unfold pathLawFrom
    cases G.rank z <;> simp [pathLaw, hz]
  rw [h, FinDist.expect_pure]
  simp [startSeq, hTz]

/-- **The hitting time at a sure wait**: from a start state `u` outside the target whose draws
all have the duration `d` and whose next start state is `v` for sure, the hitting time is `d`
plus that from `v`.  Also where `v = u` (every event from `u` ends at a terminal state that is
not a start state): then both sides are `f none`.

* `S`, `X`, `K`, `D`, `A`, `V`: the signature, the states, the scalars, the laws of waiting times,
  the times and the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommGroup A]`: the times form an additive group
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `[DecidableEq X]`: states can be compared
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `T`: the time at the states
* `τ`: the event times at the pre-event states
* `Tg`: the target
* `hsubT`: a move inside an event keeps the time
* `hland`: a move that ends an event lands at the event time of its pre-event state
* `hkeep`: along a move inside an event every draw at the landing state keeps the event time
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the target
* `d`: the duration of the wait (implicit)
* `hdu`: every draw at `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{L_v}[f ((·).map (· + d))]`, with `L_y` the image of
`G.pathLawFrom σ y` under the hitting time from `y`. -/
theorem levelCRt_hit_sureWait (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (T τ : X → A) (Tg : X → Bool)
    (hsubT : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src)
    (hland : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst = τ m.y)
    (hkeep : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y)
    {u v : X} (hTu : Tg u = false) {d : A} (hdu : ∀ p, (G.pre u).Charges p → τ p.2 - T u = d)
    (hv : ∀ y, ((G.pathLawFrom σ u).map fun hist =>
      ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD u).Charges y → y = v)
    (f : Option A → V) :
    (G.pathLawFrom σ u).expect (fun hist =>
        f (((G.startSeq u hist).find? Tg).map fun y => T y - T u)) =
      (G.pathLawFrom σ v).expect (fun hist =>
        f ((((G.startSeq v hist).find? Tg).map fun y => T y - T v).map (· + d))) := by
  have hP := (G.pathLaw_isProb hG σ hσ (G.rank u) u).map
    (fun hist => ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD u)
  have hc : ∀ φ : X → V, (((G.pathLawFrom σ u).map fun hist =>
      ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD u).expect φ) = φ v := by
    intro φ
    rw [FinDist.expect_congr _ φ (fun _ => φ v) fun y hy hy0 => by rw [hv y.1 ⟨y.2, hy, hy0⟩]]
    exact levelCRt_expect_const hP (φ v)
  by_cases huv : v = u
  · subst huv
    have h2 := G.levelCRt_split_next hG hσ T τ Tg hsubT hland hkeep hTu hdu
      (fun o => f (o.map (· + d)))
    rw [hc] at h2
    rw [G.levelCRt_split_next hG hσ T τ Tg hsubT hland hkeep hTu hdu, hc]
    simp only [↓reduceIte, Option.map_none] at h2 ⊢
    exact h2.symm
  · rw [G.levelCRt_split_next hG hσ T τ Tg hsubT hland hkeep hTu hdu, hc]
    simp only [huv, ↓reduceIte]

/-- **The hitting time at a risk of failure**: from a start state `u` outside the target, not
terminal, whose draws all have the duration 0 and whose next start state is `v` with the weight
`p` and a terminal state `z` outside the target with `1 − p`, the law of the hitting time is `p`
times that from `v` and `1 − p` on `none`.  Also where `v = u`: then both sides are `f none`.

* `S`, `X`, `K`, `D`, `A`, `V`: the signature, the states, the scalars, the laws of waiting times,
  the times and the values (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[AddCommGroup A]`: the times form an additive group
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `[DecidableEq X]`: states can be compared
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `T`: the time at the states
* `τ`: the event times at the pre-event states
* `Tg`: the target
* `hsubT`: a move inside an event keeps the time
* `hland`: a move that ends an event lands at the event time of its pre-event state
* `hkeep`: along a move inside an event every draw at the landing state keeps the event time
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the target
* `hnt`: `u` is not terminal
* `hdu`: every draw at `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the target
* `p`: the weight of `v` (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = p • E_{L_v}[f] + (1 − p) • f none`, with `L_y` the image of
`G.pathLawFrom σ y` under the hitting time from `y`. -/
theorem levelCRt_hit_failRisk (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (T τ : X → A) (Tg : X → Bool)
    (hsubT : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src)
    (hland : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst = τ m.y)
    (hkeep : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y)
    {u v z : X} (hTu : Tg u = false) (hnt : G.isTerminal u = false)
    (hdu : ∀ p, (G.pre u).Charges p → τ p.2 - T u = 0) (hz : G.isTerminal z = true)
    (hTz : Tg z = false) {p : K}
    (hN : ((G.pathLawFrom σ u).map fun hist =>
      ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD u).toFinsupp =
        Finsupp.single v p + Finsupp.single z (1 - p))
    (f : Option A → V) :
    (G.pathLawFrom σ u).expect (fun hist =>
        f (((G.startSeq u hist).find? Tg).map fun y => T y - T u)) =
      p • (G.pathLawFrom σ v).expect (fun hist =>
        f (((G.startSeq v hist).find? Tg).map fun y => T y - T v)) + (1 - p) • f none := by
  have key : ∀ f' : Option A → V, (G.pathLawFrom σ u).expect (fun hist =>
      f' (((G.startSeq u hist).find? Tg).map fun y => T y - T u)) =
      p • (if v = u then f' none else (G.pathLawFrom σ v).expect (fun hist =>
        f' (((G.startSeq v hist).find? Tg).map fun y => T y - T v))) + (1 - p) • f' none := by
    intro f'
    have hzu : z ≠ u := by
      intro h
      rw [h, hnt] at hz
      exact Bool.false_ne_true hz
    rw [G.levelCRt_split_next hG hσ T τ Tg hsubT hland hkeep hTu hdu f',
      ← FinDist.expect_toFinsupp, hN, Meas.expect_add, levelCRt_meas_expect_single,
      levelCRt_meas_expect_single]
    simp only [hzu, ↓reduceIte]
    simp only [add_zero, Option.map_id']
    rw [G.levelCRt_hit_terminal T Tg hz hTz]
  by_cases huv : v = u
  · subst huv
    have hu := key f
    simp only [↓reduceIte, ← add_smul, add_sub_cancel, one_smul] at hu
    rw [hu, ← add_smul, add_sub_cancel, one_smul]
  · rw [key f]
    simp only [huv, ↓reduceIte]

end EventGameForm

namespace TimedSit

variable {V : Type} [AddCommMonoid V] [Module ℝ V]

/-- A mean under the law of the hitting time is the mean, under the law of the histories, at the
hitting time of each history.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the timed situation over ℝ
* `h`: the human
* `g`: the goal
* `u`: the state
* `f`: the integrand on the hitting times

The result is `(σ.hitTimeLaw h g u).expect f` written as a mean under `σ.law h g u`. -/
theorem levelCRt_hitTimeLaw_expect (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (u : σ.X)
    (f : Option ℝ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.law h g u).expect (fun hist =>
      f (((σ.W.startSeq u hist).find? (σ.target h g)).map fun y => σ.t y - σ.t u)) := by
  rw [hitTimeLaw, FinDist.expect_map]
  rfl

/-- **The split of the hitting time at the first event**, on the timed part: in an admissible
timed situation, for a goal of a counted human, at a state `u` outside the goal whose event has
the duration `d`, the mean of `f` at the hitting time is the mean, under the law of the next
start state, of `f none` at `u` and of the mean of `f` at `d` plus the hitting time elsewhere.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`: the state (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the event (implicit)
* `hd`: the event from `u` has the duration `d`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{y ∼ nextLaw u}[if y = u then f none else E_{L_y}[f ((·).map
(· + d))]]`, with `L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_split (σ : TimedSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g)
    {u : σ.X} (hTu : σ.target h g u = false) {d : ℝ} (hd : σ.EventDuration u d)
    (f : Option ℝ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.nextLaw h g u).expect fun y =>
      if y = u then f none else (σ.hitTimeLaw h g y).expect fun o => f (o.map (· + d)) := by
  have hσ := (SemiMarkovSit.levelCEnd_goal hA.1 hg u).2.2
  rw [levelCRt_hitTimeLaw_expect, SemiMarkovSit.law,
    σ.W.levelCRt_split_next hA.1.1.gameWF hσ σ.t σ.τ (σ.target h g)
      (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events.land_time hA.2.events.keep hTu hd f]
  refine congrArg _ (funext fun y => ?_)
  split_ifs
  · rfl
  · rw [levelCRt_hitTimeLaw_expect]
    rfl

/-- **The hitting time at a sure wait**, on the timed part: in an admissible timed situation,
for a goal of a counted human, at a state `u` outside the goal whose event has the duration `d`
and whose next start state is `v` for sure, the law of the hitting time is that from `v` shifted
by `d`.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{L_v}[f ((·).map (· + d))]`, with `L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_sureWait (σ : TimedSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℝ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v)
    (f : Option ℝ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.hitTimeLaw h g v).expect fun o => f (o.map (· + d)) := by
  have hσ := (SemiMarkovSit.levelCEnd_goal hA.1 hg u).2.2
  rw [levelCRt_hitTimeLaw_expect, levelCRt_hitTimeLaw_expect, SemiMarkovSit.law,
    SemiMarkovSit.law, σ.W.levelCRt_hit_sureWait hA.1.1.gameWF hσ σ.t σ.τ (σ.target h g)
      (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events.land_time hA.2.events.keep hTu hd hv f]

/-- **The hitting time at a risk of failure**, on the timed part: in an admissible timed
situation, for a goal of a counted human, at a state `u` outside the goal, not terminal, whose
event has the duration 0 and whose next start state is `v` with `p` and a terminal state `z`
outside the goal with `1 − p`, the law of the hitting time is `p` times that from `v` and
`1 − p` on `none`.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = p • E_{L_v}[f] + (1 − p) • f none`, with
`L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_failRisk (σ : TimedSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p))
    (f : Option ℝ → V) :
    (σ.hitTimeLaw h g u).expect f = p • (σ.hitTimeLaw h g v).expect f + (1 - p) • f none := by
  have hσ := (SemiMarkovSit.levelCEnd_goal hA.1 hg u).2.2
  rw [levelCRt_hitTimeLaw_expect, levelCRt_hitTimeLaw_expect, SemiMarkovSit.law,
    SemiMarkovSit.law, σ.W.levelCRt_hit_failRisk hA.1.1.gameWF hσ σ.t σ.τ (σ.target h g)
      (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events.land_time hA.2.events.keep hTu hnt
      hd hz hTz hN f]

/-- **The mean discount of the hitting time is not negative**, in an admissible timed situation,
for a goal of a counted human.

* `σ`: the timed situation over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`: the state

The result is `0 ≤ E[e^{−ω τ}]` under `σ.hitTimeLaw h g u`, with `e^{−ω τ}` read as 0 at
`none`. -/
theorem levelCRt_disc_nonneg (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (u : σ.X) :
    0 ≤ (σ.hitTimeLaw h g u).expect fun o => (o.map (expFactor ω)).getD 0 := by
  have hσ := (SemiMarkovSit.levelCEnd_goal hA.1 hg u).2.2
  refine levelCEnd_expect_nonneg ((σ.W.pathLaw_isProb hA.1.1.gameWF _ hσ _ u).map _).1
    fun o _ => ?_
  rcases o with _ | k
  · exact le_rfl
  · exact (expFactor_pos ω k).le

/-- **A sure wait of duration `d` multiplies the mean discount of the hitting time by
`e^{−ω d}`**, on the timed part (hypotheses as in `TimedSit.levelCRt_sureWait`).

* `σ`: the timed situation over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only

The result is `E_u[e^{−ω τ}] = e^{−ω d} E_v[e^{−ω τ}]` under the laws of the hitting time. -/
theorem levelCRt_disc_sureWait (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℝ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v) :
    ((σ.hitTimeLaw h g u).expect fun o => (o.map (expFactor ω)).getD 0) =
      expFactor ω d * (σ.hitTimeLaw h g v).expect fun o => (o.map (expFactor ω)).getD 0 := by
  rw [σ.levelCRt_sureWait hA hg hTu hd hv, ← FinDist.expect_const_mul]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · simp
  · simp [expFactor_add, mul_comm]

/-- **A risk `1 − p` of failure multiplies the mean discount of the hitting time by `p`**, on
the timed part (hypotheses as in `TimedSit.levelCRt_failRisk`).

* `σ`: the timed situation over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`

The result is `E_u[e^{−ω τ}] = p E_v[e^{−ω τ}]` under the laws of the hitting time. -/
theorem levelCRt_disc_failRisk (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p)) :
    ((σ.hitTimeLaw h g u).expect fun o => (o.map (expFactor ω)).getD 0) =
      p * (σ.hitTimeLaw h g v).expect fun o => (o.map (expFactor ω)).getD 0 := by
  rw [σ.levelCRt_failRisk hA hg hTu hnt hd hz hTz hN]
  simp

end TimedSit

namespace TickSit

variable {V : Type} [AddCommMonoid V] [Module ℝ V]

/-- A mean under the law of the hitting time is the mean, under the law of the histories, at the
hitting time of each history (Tick domain).

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the situation of the Tick domain over ℝ
* `h`: the human
* `g`: the goal
* `u`: the state
* `f`: the integrand on the hitting times

The result is `(σ.hitTimeLaw h g u).expect f` written as a mean under `σ.law h g u`. -/
theorem levelCRt_hitTimeLaw_expect (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (u : σ.X)
    (f : Option ℤ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.law h g u).expect (fun hist =>
      f (((σ.W.startSeq u hist).find? (σ.target h g)).map fun y => σ.t y - σ.t u)) := by
  rw [hitTimeLaw, FinDist.expect_map]
  rfl

/-- **The integer times of an admissible situation of the Tick domain**: a move inside an event
keeps the time, a move that ends an event lands at the event time of its pre-event state, and
along a move inside an event every draw at the landing state keeps the event time.

* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible

The result is the conjunction of the three facts, in the integers. -/
theorem levelCRt_times (σ : TickSit ℝ) (hA : σ.Adm) :
    (∀ m, σ.W.IsMove m → σ.W.wp m.e m.y = false → σ.t m.dst = σ.t m.src) ∧
    (∀ m, σ.W.IsMove m → σ.W.wp m.e m.y = true → σ.t m.dst = σ.τ m.y) ∧
    (∀ m, σ.W.IsMove m → σ.W.wp m.e m.y = false →
      ∀ p, (σ.W.pre m.dst).Charges p → σ.τ p.2 = σ.τ m.y) := by
  refine ⟨fun m hm hwp => ?_, fun m hm hwp => ?_, fun m hm hwp p hp => ?_⟩
  · have h1 : (σ.t m.dst : ℝ) = σ.t m.src := (hA.1.time m hm).2 hwp
    exact_mod_cast h1
  · have h1 : (σ.t m.dst : ℝ) = σ.τ m.y := hA.1.events.land_time m hm hwp
    exact_mod_cast h1
  · have h1 : (σ.τ p.2 : ℝ) = σ.τ m.y := hA.1.events.keep m hm hwp p hp
    exact_mod_cast h1

/-- **The split of the hitting time at the first event**, on the Tick domain: as
`TimedSit.levelCRt_split`, with integer times.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`: the state (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the event, an integer (implicit)
* `hd`: the event from `u` has the duration `d`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{y ∼ nextLaw u}[if y = u then f none else E_{L_y}[f ((·).map
(· + d))]]`, with `L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_split (σ : TickSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g)
    {u : σ.X} (hTu : σ.target h g u = false) {d : ℤ} (hd : σ.EventDuration u d)
    (f : Option ℤ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.nextLaw h g u).expect fun y =>
      if y = u then f none else (σ.hitTimeLaw h g y).expect fun o => f (o.map (· + d)) := by
  have hσ := (levelCEnd_goal hA hg u).2.2
  obtain ⟨h1, h2, h3⟩ := σ.levelCRt_times hA
  rw [levelCRt_hitTimeLaw_expect, law, σ.W.levelCRt_split_next hA.1.gameWF hσ σ.t σ.τ
    (σ.target h g) h1 h2 h3 hTu hd f]
  refine congrArg _ (funext fun y => ?_)
  split_ifs
  · rfl
  · rw [levelCRt_hitTimeLaw_expect]
    rfl

/-- **The hitting time at a sure wait**, on the Tick domain: as `TimedSit.levelCRt_sureWait`,
with an integer duration.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait, an integer (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = E_{L_v}[f ((·).map (· + d))]`, with `L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_sureWait (σ : TickSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℤ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v)
    (f : Option ℤ → V) :
    (σ.hitTimeLaw h g u).expect f = (σ.hitTimeLaw h g v).expect fun o => f (o.map (· + d)) := by
  have hσ := (levelCEnd_goal hA hg u).2.2
  obtain ⟨h1, h2, h3⟩ := σ.levelCRt_times hA
  rw [levelCRt_hitTimeLaw_expect, levelCRt_hitTimeLaw_expect, law, law,
    σ.W.levelCRt_hit_sureWait hA.1.gameWF hσ σ.t σ.τ (σ.target h g) h1 h2 h3 hTu hd hv f]

/-- **The hitting time at a risk of failure**, on the Tick domain: as
`TimedSit.levelCRt_failRisk`.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`
* `f`: the integrand on the hitting times

The result is `E_{L_u}[f] = p • E_{L_v}[f] + (1 − p) • f none`, with
`L_y = σ.hitTimeLaw h g y`. -/
theorem levelCRt_failRisk (σ : TickSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p))
    (f : Option ℤ → V) :
    (σ.hitTimeLaw h g u).expect f = p • (σ.hitTimeLaw h g v).expect f + (1 - p) • f none := by
  have hσ := (levelCEnd_goal hA hg u).2.2
  obtain ⟨h1, h2, h3⟩ := σ.levelCRt_times hA
  rw [levelCRt_hitTimeLaw_expect, levelCRt_hitTimeLaw_expect, law, law,
    σ.W.levelCRt_hit_failRisk hA.1.gameWF hσ σ.t σ.τ (σ.target h g) h1 h2 h3 hTu hnt hd hz hTz
      hN f]

/-- **The mean discount of the hitting time is not negative**, in an admissible situation of the
Tick domain, for a goal of a counted human.

* `σ`: the situation of the Tick domain over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`: the state

The result is `0 ≤ E[e^{−ω τ}]` under `σ.hitTimeLaw h g u`, with `e^{−ω τ}` read as 0 at
`none`. -/
theorem levelCRt_disc_nonneg (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (u : σ.X) :
    0 ≤ (σ.hitTimeLaw h g u).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  have hσ := (levelCEnd_goal hA hg u).2.2
  refine levelCEnd_expect_nonneg ((σ.W.pathLaw_isProb hA.1.gameWF _ hσ _ u).map _).1
    fun o _ => ?_
  rcases o with _ | k
  · exact le_rfl
  · exact (expFactor_pos ω k).le

/-- **A sure wait of duration `d` multiplies the mean discount of the hitting time by
`e^{−ω d}`**, on the Tick domain (hypotheses as in `TickSit.levelCRt_sureWait`).

* `σ`: the situation of the Tick domain over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait, an integer (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only

The result is `E_u[e^{−ω τ}] = e^{−ω d} E_v[e^{−ω τ}]` under the laws of the hitting time. -/
theorem levelCRt_disc_sureWait (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℤ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v) :
    ((σ.hitTimeLaw h g u).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0) =
      expFactor ω d *
        (σ.hitTimeLaw h g v).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  rw [σ.levelCRt_sureWait hA hg hTu hd hv, ← FinDist.expect_const_mul]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · simp
  · simp [expFactor_add, mul_comm]

/-- **A risk `1 − p` of failure multiplies the mean discount of the hitting time by `p`**, on
the Tick domain (hypotheses as in `TickSit.levelCRt_failRisk`).

* `σ`: the situation of the Tick domain over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`

The result is `E_u[e^{−ω τ}] = p E_v[e^{−ω τ}]` under the laws of the hitting time. -/
theorem levelCRt_disc_failRisk (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p)) :
    ((σ.hitTimeLaw h g u).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0) =
      p * (σ.hitTimeLaw h g v).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  rw [σ.levelCRt_failRisk hA hg hTu hnt hd hz hTz hN]
  simp

end TickSit

end SafeAgents

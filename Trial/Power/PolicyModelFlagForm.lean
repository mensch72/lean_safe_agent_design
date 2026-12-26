import Trial.Power.PolicyModelChangeLaws

/-!
# Trial: A possible change to a harmful policy: two ways to write it down agree

The switching basis has two Lean forms: a policy model that reads a flag of the state
(`PolicyModel.switching`), and the recursion with the flag as an index of the capability
components (`switchStaged`).  Here the form whose states carry the flag is built, and the two
agree on the capability of every aim.

* `EventGameForm.withSwitchFlag G stayP`: the states are pairs of a state of `G` and the flag; a
  move from an unflagged state lands unflagged with probability `stayP` and flagged otherwise; a
  move from a flagged state lands flagged.  It is the analogue of `RoundModel.withSwitch` for event
  game forms, with a probability that may depend on the move.
* `EventGameForm.withSwitchFlag_rankLaw`, `EventGameForm.withSwitchFlag_flag_stays`: every move
  lowers the rank; the flag, once set, stays: the change happens at most once and for good.
* `switchValue_eq_flagForm`: if the change is independent of the discounting given the move (exact
  for waits of fixed length), the capability under `PolicyModel.switching` on the flagged form is
  the component of `switchValue` with the flag.

For random waits the change is drawn jointly with the wait (ruling 75).  `switchStaged` with
`SwitchWeights.perTime` covers this; the flagged form does not, because its waits do not depend on
the flag.

The aggregates are not compared: on the flagged form the path law contains the changes, in
`switchStaged` it is the law of `path` without a change.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D V Γ : Type}

/-- The form whose **states carry the switch flag** (`true`: the change has happened).  Players do
not observe the flag; menus, waits and ranks read the first component.  The analogue of
`RoundModel.withSwitch` for event game forms.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Ring K]`: the scalars form a ring (for the probability of a change)
* `G`: the event game form
* `stayP`: the probability of no change during a move, from the event, the state of the draw, the
  action and the landing state

The result is the form on the states `X × Bool`. -/
def EventGameForm.withSwitchFlag [Ring K] (G : EventGameForm S X K D)
    (stayP : S.E → X → S.A → X → K) : EventGameForm S (X × Bool) K D where
  info i z := G.info i z.1
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, z.2))
  land e z a := (G.land e z.1 a).bind fun x' =>
    if z.2 then FinDist.pure (x', true)
    else ⟨[((x', true), 1 - stayP e z.1 a x'), ((x', false), stayP e z.1 a x')]⟩
  hold m := G.hold ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩
  wp e z := G.wp e z.1
  rank z := G.rank z.1

/-- auxiliary: a charged landing state of the flagged form lies over a charged landing state

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Ring K]`: the scalars form a ring
* `G`: the event game form
* `stayP`: the probability of no change during a move
* `e`, `z`, `a`, `z'`: the event, the state of the draw, the action and the landing state
* `h`: `z'` is charged

The result: `z'.1` is charged by `G.land e z.1 a`, and `z'.2` holds if `z.2` does. -/
theorem EventGameForm.withSwitchFlag_land [Ring K] (G : EventGameForm S X K D)
    (stayP : S.E → X → S.A → X → K) {e : S.E} {z : X × Bool} {a : S.A} {z' : X × Bool}
    (h : ((G.withSwitchFlag stayP).land e z a).Charges z') :
    (G.land e z.1 a).Charges z'.1 ∧ (z.2 = true → z'.2 = true) := by
  obtain ⟨x', hx', h'⟩ := FinDist.Charges.of_bind h
  by_cases hz : z.2 = true
  · rw [ite_eq_left hz] at h'
    rw [FinDist.Charges.of_pure h']
    exact ⟨hx', fun _ => rfl⟩
  · rw [ite_eq_right hz] at h'
    obtain ⟨w, hw, -⟩ := h'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨hx', fun h => absurd h hz⟩

/-- **Every move of the flagged form lowers the rank** when every move of the given form does.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Ring K]`: the scalars form a ring
* `G`: the event game form
* `hG`: every move of `G` lowers the rank
* `stayP`: the probability of no change during a move

The result is `(G.withSwitchFlag stayP).RankLaw`. -/
theorem EventGameForm.withSwitchFlag_rankLaw [Ring K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (stayP : S.E → X → S.A → X → K) : (G.withSwitchFlag stayP).RankLaw := by
  rintro ⟨z, e, y, a, z'⟩ ⟨hp, ha, hl⟩
  obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hG ⟨z.1, p.1, p.2, a, z'.1⟩ ⟨hp, ha, (G.withSwitchFlag_land stayP hl).1⟩

/-- **The change happens at most once and for good**: a move from a flagged state ends in a
flagged state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Ring K]`: the scalars form a ring
* `G`: the event game form
* `stayP`: the probability of no change during a move
* `m`: the move
* `hm`: it is a move of the flagged form
* `h`: the flag is set before the move

The result is that the flag is set after the move. -/
theorem EventGameForm.withSwitchFlag_flag_stays [Ring K] (G : EventGameForm S X K D)
    (stayP : S.E → X → S.A → X → K) {m : Move S (X × Bool)}
    (hm : (G.withSwitchFlag stayP).IsMove m) (h : m.src.2 = true) : m.dst.2 = true := by
  obtain ⟨p, -, he⟩ := FinDist.charges_map_iff.1 hm.1
  have hy : m.y.2 = true := by rw [← (Prod.mk.inj he).2]; exact h
  exact (G.withSwitchFlag_land stayP hm.2.2).2 hy

/-- The data of the joint recursion on the states with the flag: the same data, read on the first
components.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `J`: the data of the joint recursion

The result is the data on the states `X × Bool`. -/
def JointData.onFlag (J : JointData S X K Γ) : JointData S (X × Bool) K Γ where
  ai := J.ai
  cm g m := J.cm g ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩
  κ g m := J.κ g ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩
  cont g z := J.cont g z.1
  σ g e z := J.σ g e z.1
  F z c := J.F z.1 c
  κ₀ m := J.κ₀ ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩
  σ₀ e z := J.σ₀ e z.1

/-- A policy model on the states with the flag that does not read the flag.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `p`: the policy model on the states without the flag

The result is the policy model `fun e z q => p e z.1 q`. -/
def PolicyModel.onFlag (p : PolicyModel S X K V) : PolicyModel S (X × Bool) K V :=
  fun e z q => p e z.1 q

/-- A policy model that does not read the flag obeys the laws on the flagged form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Ring K]`, `[PartialOrder K]`: the scalars form a ring with an order
* `G`: the event game form
* `stayP`: the probability of no change during a move
* `p`: the policy model
* `hp`: it obeys the laws of a policy model on `G`

The result is `p.onFlag.IsModel (G.withSwitchFlag stayP)`. -/
theorem PolicyModel.onFlag_isModel [Ring K] [PartialOrder K] {G : EventGameForm S X K D}
    (stayP : S.E → X → S.A → X → K) {p : PolicyModel S X K V} (hp : p.IsModel G) :
    p.onFlag.IsModel (G.withSwitchFlag stayP) where
  onMenu e z q a h := hp.onMenu e z.1 q a h
  reads e z q q' h := hp.reads e z.1 q q' h
  prob z d hd hne q := by
    obtain ⟨p', hp', he⟩ := FinDist.charges_map_iff.1 hd
    have hd' : (G.pre z.1).Charges (d.1, d.2.1) := by rw [← he]; exact hp'
    exact hp.prob z.1 (d.1, d.2.1) hd' hne q

/-- **The two forms of the switching basis agree on capability**: on the form whose states carry
the flag, the capability of the aim `g` under the policy model that reads the flag is, at the state
`x` with the flag `b`, the component `(b, g)` of the recursion with the flag as an index.  The
models before and after the change read the capability components only; the weight of the
continuation of `g` is split by the probability of no change, which does not depend on the aim.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[CommRing K]`, `[PartialOrder K]`: the scalars form a commutative ring with an order
* `G`: the event game form
* `hG`: every move lowers the rank
* `J`: the data of the joint recursion
* `stayP`: the probability of no change during a move
* `w`: the weights of the change
* `hstay`, `hleave`: `w` splits the weight of the continuation by `stayP`
* `planned`, `alt`: for each aim, the policy models before and after the change
* `hpl`, `ha`: they obey the laws of a policy model on `G`
* `hplc`, `hac`: they read the capability components only
* `path`, `path'`: the policy models for the path law on the two forms
* `hp`, `hp'`: they obey the laws of a policy model on their forms
* `hσ`, `hσ₀`: the behaviours of the other players are on the menu
* `x`: the state
* `b`: whether the change has happened
* `g`: the aim

The result is the equation of the two capability components. -/
theorem switchValue_eq_flagForm [CommRing K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) (stayP : S.E → X → S.A → X → K)
    (w : SwitchWeights S X K Γ)
    (hstay : ∀ g x e y a x', w.stay g ⟨x, e, y, a, x'⟩ = stayP e y a x' * J.κ g ⟨x, e, y, a, x'⟩)
    (hleave : ∀ g x e y a x',
      w.leave g ⟨x, e, y, a, x'⟩ = (1 - stayP e y a x') * J.κ g ⟨x, e, y, a, x'⟩)
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) (hplc : ∀ g, (planned g).ReadsFst G)
    (hac : ∀ g, (alt g).ReadsFst G) {path : PolicyModel S X K ((Γ → K) × K)}
    {path' : PolicyModel S (X × Bool) K ((Γ → K) × K)} (hp : path.IsModel G)
    (hp' : path'.IsModel (G.withSwitchFlag stayP)) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (x : X) (b : Bool) (g : Γ) :
    (jointValue (G.withSwitchFlag stayP) J.onFlag
        (fun g => PolicyModel.switching Prod.snd (planned g).onFlag (alt g).onFlag) path'
        (x, b)).1 g
      = (switchValue G J w planned alt path x).1 (b, g) := by
  have hE : ∀ g, (PolicyModel.switching Prod.snd (planned g).onFlag (alt g).onFlag).IsModel
      (G.withSwitchFlag stayP) := fun g => PolicyModel.switching_isModel Prod.snd
    (PolicyModel.onFlag_isModel stayP (hpl g)) (PolicyModel.onFlag_isModel stayP (ha g))
  have h1 := fun z => jointValue_eq (G.withSwitchFlag_rankLaw hG stayP) J.onFlag hE hp'
    (fun g e z => hσ g e z.1) (fun e z => hσ₀ e z.1) z
  have h2 := fun x => Staged.value_eq hG (switchStaged_local G J w hpl ha hp hσ hσ₀)
    (fun _ => (fun _ => 0, 0)) x
  generalize hV' : jointValue (G.withSwitchFlag stayP) J.onFlag
    (fun g => PolicyModel.switching Prod.snd (planned g).onFlag (alt g).onFlag) path' = V' at h1 ⊢
  have h2 : ∀ x, switchValue G J w planned alt path x
      = (switchStaged G J w planned alt path).step x (switchValue G J w planned alt path) := h2
  generalize hV : switchValue G J w planned alt path = V at h2 ⊢
  suffices H : ∀ n x, G.rank x = n → ∀ b g, (V' (x, b)).1 g = (V x).1 (b, g) from
    H _ x rfl b g
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx b g
    rw [h1 (x, b), h2 x]
    -- the values of the actions agree in the capability components
    have hq : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, ∀ g,
        ((jointStaged (G.withSwitchFlag stayP) J.onFlag
          (fun g => PolicyModel.switching Prod.snd (planned g).onFlag (alt g).onFlag) path').land
            (x, b) p.1 (p.2, b) a V').1 g
          = ((switchStaged G J w planned alt path).land x p.1 p.2 a V).1 (b, g) := by
      intro p hpc a hm g
      show ((G.land p.1 p.2 a).bind fun x' =>
            if b then (FinDist.pure (x', true) : FinDist K (X × Bool))
            else ⟨[((x', true), 1 - stayP p.1 p.2 a x'), ((x', false), stayP p.1 p.2 a x')]⟩).expect
          (fun z => J.cm g ⟨x, p.1, p.2, a, z.1⟩ + J.κ g ⟨x, p.1, p.2, a, z.1⟩ * (V' z).1 g)
        = (G.land p.1 p.2 a).expect fun x' => J.cm g ⟨x, p.1, p.2, a, x'⟩
          + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (V x') (b, g)
      rw [FinDist.expect_bind]
      refine expect_congr_charges _ _ _ fun x' hx' => ?_
      have hlt : G.rank x' < n := hx ▸ hG ⟨x, p.1, p.2, a, x'⟩ ⟨hpc, hm, hx'⟩
      cases b with
      | true =>
        show (FinDist.pure (x', true) : FinDist K (X × Bool)).expect
            (fun z => J.cm g ⟨x, p.1, p.2, a, z.1⟩ + J.κ g ⟨x, p.1, p.2, a, z.1⟩ * (V' z).1 g) = _
        rw [FinDist.expect_pure]
        show J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (V' (x', true)).1 g
          = J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (V x').1 (true, g)
        rw [ih _ hlt x' rfl true g]
      | false =>
        show ((1 - stayP p.1 p.2 a x') • (J.cm g ⟨x, p.1, p.2, a, x'⟩
              + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (V' (x', true)).1 g)
            + (stayP p.1 p.2 a x' • (J.cm g ⟨x, p.1, p.2, a, x'⟩
              + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (V' (x', false)).1 g) + 0))
          = J.cm g ⟨x, p.1, p.2, a, x'⟩ + (w.stay g ⟨x, p.1, p.2, a, x'⟩ * (V x').1 (false, g)
            + w.leave g ⟨x, p.1, p.2, a, x'⟩ * (V x').1 (true, g))
        rw [ih _ hlt x' rfl true g, ih _ hlt x' rfl false g, hstay, hleave, smul_eq_mul,
          smul_eq_mul]
        ring
    -- the action stages agree if the values of the actions do
    have hact : ∀ (e : S.E) (y : X) (q₁ : S.A → (Γ → K) × K) (q₂ : S.A → (Bool × Γ → K) × K),
        (∀ a ∈ G.menuAt e y, ∀ g, (q₁ a).1 g = (q₂ a).1 (b, g)) →
        ((jointStaged (G.withSwitchFlag stayP) J.onFlag
          (fun g => PolicyModel.switching Prod.snd (planned g).onFlag (alt g).onFlag) path').act
            (x, b) e (y, b) q₁).1 g
          = ((switchStaged G J w planned alt path).act x e y q₂).1 (b, g) := by
      intro e y q₁ q₂ hq
      by_cases hai : J.ai (S.owner e) = true
      · rw [jointStaged_act_ai (G.withSwitchFlag stayP) J.onFlag _ path' (x, b) e (y, b) hai,
          switchStaged_act_ai G J w planned alt path x e y hai]
        cases b with
        | true =>
          show (alt g e y q₁).expect (fun a => (q₁ a).1 g)
            = (alt g e y fun a => atFlag true (q₂ a)).expect fun a => (q₂ a).1 (true, g)
          rw [hac g e y q₁ (fun a => atFlag true (q₂ a)) fun a hm => funext (hq a hm)]
          exact expect_congr_charges _ _ _ fun a h => hq a ((ha g).onMenu e y _ a h) g
        | false =>
          show (planned g e y q₁).expect (fun a => (q₁ a).1 g)
            = (planned g e y fun a => atFlag false (q₂ a)).expect fun a => (q₂ a).1 (false, g)
          rw [hplc g e y q₁ (fun a => atFlag false (q₂ a)) fun a hm => funext (hq a hm)]
          exact expect_congr_charges _ _ _ fun a h => hq a ((hpl g).onMenu e y _ a h) g
      · rw [jointStaged_act_other (G.withSwitchFlag stayP) J.onFlag _ path' (x, b) e (y, b) hai,
          switchStaged_act_other G J w planned alt path x e y hai]
        exact expect_congr_charges _ _ _ fun a h => hq a (hσ g e y a h) g
    show (if (G.withSwitchFlag stayP).isTerminal (x, b) then J.cont g x else 0)
        + (((G.pre x).map fun p => (p.1, (p.2, b))).expect _)
      = (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect _
    have ht : (G.withSwitchFlag stayP).isTerminal (x, b) = G.isTerminal x := by
      show (((G.pre x).map fun p => (p.1, (p.2, b))).entries).isEmpty = (G.pre x).entries.isEmpty
      exact List.isEmpty_map
    rw [ht, FinDist.expect_map]
    congr 1
    refine expect_congr_charges _ _ _ fun p hpc => ?_
    exact hact p.1 p.2 _ _ (hq p hpc)

end SafeAgents

import SafeAgents.Analyst.Interp
import SafeAgents.Mind.BeliefExact
import SafeAgents.Mind.BeliefFactor

/-!
# Exact beliefs along an interpretation map (plan tasks 8.1 and 8.2)

The interpretation map of an AI player's model commutes with the dynamics, and the sensor of the AI
player reads nothing of reality but what its model contains (`InterpMap.ReadsImage`).  Then what it
computes in its model is right about reality:

* the unnormalised joint of the forward algorithm in the model is the image of that in reality
  (`Commutes.fwd_eq`), and the image of an exact posterior in reality is an exact posterior in the
  model (`Commutes.isPosteriorOf`);
* the law of the visited states in the model is the image of that in reality (`Commutes.occ_eq`),
  and beliefs attached to a memory that the model contains are exact in the model if and only if
  they are exact in reality (`Commutes.isBeliefAt_iff`);
* so an AI player that filters by Bayes' rule in its own, coarser, model has exact beliefs in
  reality about all that its model describes (`CommutesOpen.filter_exact`); the memory is carried
  along by `CommutesOpen.onMind`.

**The hypothesis on the sensor is needed** (`NoisySensor.posterior_ne`): a thermometer that the
model leaves out gives in reality the posterior 3/4, and no sensor of the model gives it.

`S`, `X`, `K`, `D`, `Ω` always name the signature, the states, the scalars, the laws of waiting
times and the readings; a prime marks the model.
-/

namespace SafeAgents

open Mind

/-- **images of posteriors**: normalising and forgetting commute.

* `h`: `Mind.IsPosteriorOf b j`
* `X`, `Y`, `K`, `[CommSemiring K]`: the points of the two sides and the scalars
* `f`: the map of the points
* `b`, `j`: a posterior and the joint measure, with `h`: `b` is `j` normalised

The result is that the image of `b` is the image of `j` normalised. -/
theorem Mind.IsPosteriorOf.map {X Y K : Type} [CommSemiring K] (f : X → Y) {b j : Meas K X}
    (h : IsPosteriorOf b j) : IsPosteriorOf (Meas.map f b) (Meas.map f j) := by
  have hj : j = Meas.mass j • b := Finsupp.ext fun x => by
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
    exact (h x).symm
  intro y
  rw [Meas.mass_map]
  conv_rhs => rw [hj, Meas.map, Finsupp.mapDomain_smul]
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

namespace InterpMap

variable {S S' : GameSig} {X X' K D Ω : Type} {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}

/-- **the sensor reads the image only**: the reading at a move of reality is the reading that the
model's sensor has at the image of the move.

* `S`, `S'`, `X`, `X'`, `Ω`: as in the header
* `φ`: the interpretation map
* `see`, `see'`: the sensor in reality and in the model

The result is a proposition. -/
def ReadsImage (φ : InterpMap S S' X X') (see : Sensor S X Ω) (see' : Sensor S' X' Ω) : Prop :=
  ∀ m, see.ofMove m = see'.ofMove (φ.move m)

/-- one step of the forward algorithm, as an expectation

* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `S`, `X`, `K`, `D`, `Ω`, `[Semiring K]`, `[DecidableEq Ω]`: as in the header, readings can be
  compared
* `G`, `σ`, `see`: the model, the policy and the sensor
* `b`, `ω`: the measure before the move and the reading
* `V`, `f`: a module and a function on the states

The result is the expectation of `f` under `bayesStep`. -/
theorem expect_bayesStep [Semiring K] [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (b : FinDist K X)
    (ω : Ω) (f : X → V) : (bayesStep G σ see b ω).expect f
      = b.expect fun x => (G.moveLaw σ x).expect fun m =>
          if see.ofMove m = ω then f m.dst else 0 := by
  simp only [bayesStep, FinDist.expect_map, FD.expect_filter, FinDist.expect_bind,
    decide_eq_true_eq]

/-- **the forward algorithm along a map that commutes**: from corresponding priors, after every
sequence of readings, the measure in the model is the image of that in reality.

* `h`, `hs`: `φ.Commutes G σ G' σ'`; `φ.ReadsImage see see'`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `Ω`, `[Semiring K]`, `[DecidableEq Ω]`: as in `expect_bayesStep`
* `φ`, `G`, `σ`, `G'`, `σ'`: the interpretation map, reality and the model, with `h`: it commutes
* `see`, `see'`: the sensors, with `hs`: that of reality reads the image only
* `o`: the readings
* `b`, `b'`: the priors in reality and in the model, with `hb`: `b'` denotes the image of `b`

The result is an equality of measures on the states of the model. -/
theorem Commutes.fwd_eq [Semiring K] [DecidableEq Ω] (h : φ.Commutes G σ G' σ')
    {see : Sensor S X Ω} {see' : Sensor S' X' Ω} (hs : φ.ReadsImage see see') (o : List Ω) :
    ∀ {b : FinDist K X} {b' : FinDist K X'}, b'.toFinsupp = Meas.map φ.st b.toFinsupp →
      (fwd G' σ' see' b' o).toFinsupp = Meas.map φ.st (fwd G σ see b o).toFinsupp := by
  induction o with
  | nil => exact fun hb => hb
  | cons ω o ih =>
    intro b b' hb
    refine ih ?_
    rw [← FinDist.toFinsupp_map]
    change (bayesStep G' σ' see' b' ω).expect _ = ((bayesStep G σ see b ω).map φ.st).expect _
    rw [FinDist.expect_map, expect_bayesStep, expect_bayesStep, ← FinDist.expect_toFinsupp b', hb,
      Meas.expect_map, FinDist.expect_toFinsupp]
    refine congrArg _ (funext fun x => ?_)
    rw [← FinDist.expect_toFinsupp, h.law, Meas.expect_map, FinDist.expect_toFinsupp]
    refine congrArg _ (funext fun m => ?_)
    rw [hs m]
    rfl

/-- **the image of the exact posterior is the exact posterior of the model**

* `[CommSemiring K]`: `K` is a commutative semiring
* `h₀`, `hb`: `b₀'.toFinsupp = Meas.map φ.st b₀.toFinsupp`; `Mind.IsPosteriorOf b (Mind.fwd G σ see
  b₀ o).toFinsupp`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `Ω`, `[DecidableEq Ω]`, `φ`, `G`, `σ`, `G'`, `σ'`, `h`, `see`,
  `see'`, `hs`, `o`: as in `Commutes.fwd_eq`, with `[CommSemiring K]`
* `b₀`, `b₀'`: the priors, with `h₀`: that of the model denotes the image of that of reality
* `b`: the posterior in reality after the readings `o`, with `hb`

The result is that the image of `b` is the model's posterior after the same readings. -/
theorem Commutes.isPosteriorOf [CommSemiring K] [DecidableEq Ω] (h : φ.Commutes G σ G' σ')
    {see : Sensor S X Ω} {see' : Sensor S' X' Ω} (hs : φ.ReadsImage see see') (o : List Ω)
    {b₀ : FinDist K X} {b₀' : FinDist K X'} (h₀ : b₀'.toFinsupp = Meas.map φ.st b₀.toFinsupp)
    {b : Meas K X} (hb : IsPosteriorOf b (fwd G σ see b₀ o).toFinsupp) :
    IsPosteriorOf (Meas.map φ.st b) (fwd G' σ' see' b₀' o).toFinsupp := by
  rw [h.fwd_eq hs o h₀]
  exact hb.map φ.st

/-- **the law of the visited states along a map that commutes**

* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`, `φ`, `G`, `σ`, `G'`, `σ'`, `h`: as in
  `Commutes.fwd_eq`
* `hG`, `hG'`, `hσ`, `hσ'`: the rank laws, and the policies choose from the menus
* `x`: the state of reality at the start

The result is an equality of measures on the states of the model. -/
theorem Commutes.occ_eq [Semiring K] (h : φ.Commutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (x : X) :
    occ G' σ' (φ.st x) = Meas.map φ.st (occ G σ x) := by
  suffices key : ∀ n x, G.rank x = n → occ G' σ' (φ.st x) = Meas.map φ.st (occ G σ x) from
    key _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    rw [Mind.occ_eq G' σ' hG' hσ', Mind.occ_eq G σ hG hσ, ← FinDist.expect_toFinsupp, h.law,
      Meas.expect_map, FinDist.expect_toFinsupp]
    refine Eq.trans ?_ (map_add (Finsupp.lmapDomain K K φ.st) _ _).symm
    rw [FD.map_expect]
    refine congrArg₂ _ (Finsupp.mapDomain_single).symm
      (FinDist.expect_congr _ _ _ fun q hq h0 => ?_)
    obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ ⟨q.2, hq, h0⟩
    have hlt := hG _ hm
    exact ih _ (by rw [← hn, ← hs]; exact hlt) _ rfl

/-- **beliefs of a memory are exact in the model if and only if they are exact in reality**, for a
memory that the model contains and beliefs about something that the model contains.

* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`, `φ`, `G`, `σ`, `G'`, `σ'`, `h`, `hG`, `hG'`, `hσ`,
  `hσ'`: as in `Commutes.occ_eq`
* `Mem`, `Y`, `[DecidableEq Mem]`: the memory states and what the beliefs are about
* `mem'`, `about'`: the memory and the content, read off a state of the model; in reality they are
  read through the map
* `bel`: the belief at every memory state
* `x₀`: the state of reality at the start

The result is an equivalence of the two statements `IsBeliefAt`. -/
theorem Commutes.isBeliefAt_iff [Semiring K] {Mem Y : Type} [DecidableEq Mem]
    (h : φ.Commutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw) (hσ : σ.OnMenu G)
    (hσ' : σ'.OnMenu G') (mem' : X' → Mem) (about' : X' → Y) (bel : Mem → FinDist K Y) (x₀ : X) :
    IsBeliefAt G' σ' (φ.st x₀) mem' about' bel
      ↔ IsBeliefAt G σ x₀ (mem' ∘ φ.st) (about' ∘ φ.st) bel := by
  have hf : ∀ (j : Meas K X) (μ : Mem),
      fibre mem' (Meas.map φ.st j) μ = Meas.map φ.st (fibre (mem' ∘ φ.st) j μ) := by
    intro j μ
    unfold fibre Meas.map
    induction j using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, Finsupp.filter_zero, Finsupp.filter_zero,
        Finsupp.mapDomain_zero]
    | add j j' hj hj' => simp only [Finsupp.mapDomain_add, Finsupp.filter_add, hj, hj']
    | single x c =>
      by_cases hx : mem' (φ.st x) = μ
      · rw [Finsupp.mapDomain_single, Finsupp.filter_single_of_pos (fun y => mem' y = μ) hx,
          Finsupp.filter_single_of_pos (fun y => (mem' ∘ φ.st) y = μ) hx, Finsupp.mapDomain_single]
      · rw [Finsupp.mapDomain_single, Finsupp.filter_single_of_neg (fun y => mem' y = μ) hx,
          Finsupp.filter_single_of_neg (fun y => (mem' ∘ φ.st) y = μ) hx, Finsupp.mapDomain_zero]
  refine forall_congr' fun μ => ?_
  rw [h.occ_eq hG hG' hσ hσ', hf, Meas.map_map]

/-- the interpretation map with a memory on both sides, which it keeps

* `Mem`: the states of the memory
* `S`, `S'`, `X`, `X'`, `φ`: as in `ReadsImage`; `Mem`: the memory states

The result is an interpretation map between the states with the memory. -/
def onMind (φ : InterpMap S S' X X') (Mem : Type) : InterpMap S S' (X × Mem) (X' × Mem) :=
  ⟨Prod.map φ.st id, φ.E, φ.A⟩

/-- **a map that commutes still commutes when the AI player's memory is added**, if its sensor
reads the image only: the memory is updated alike in reality and in the model.

* `h`: `φ.CommutesOpen G G'`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `Ω`, `[Semiring K]`, `φ`, `G`, `G'`: as in the header, with `h`:
  the map commutes with the open dynamics
* `see`, `see'`, `hs`: the sensors; that of reality reads the image only
* `Mem`, `upd`: the memory states and their update

The result is `CommutesOpen` for `φ.onMind Mem` and the two models with the memory. -/
theorem CommutesOpen.onMind [Semiring K] {Mem : Type} (h : φ.CommutesOpen G G')
    {see : Sensor S X Ω} {see' : Sensor S' X' Ω} (hs : φ.ReadsImage see see')
    (upd : Mem → Ω → Mem) :
    (φ.onMind Mem).CommutesOpen (withMind G see upd) (withMind G' see' upd) where
  pre z := by
    simp only [withMind, EventGameForm.augment, FinDist.toFinsupp_map, InterpMap.onMind,
      Prod.map_fst, h.pre, Meas.map_map]
    rfl
  land e z a := by
    simp only [withMind, EventGameForm.augment, FinDist.toFinsupp_map, InterpMap.onMind,
      Prod.map_fst, h.land, Meas.map_map]
    refine congrArg (fun f => Meas.map f _) (funext fun x' => ?_)
    exact Prod.ext rfl (congrArg (upd z.2) (hs ⟨z.1, e, z.1, a, x'⟩).symm)
  term z := by
    simp only [withMind, EventGameForm.augment_isTerminal]
    exact h.term z.1
  wp e z := h.wp e z.1
  hold m := h.hold m.forget

/-- **Bayes' rule in a coarser model gives exact beliefs in reality**: if the map commutes, the
sensor reads the image only and the AI player's filter is Bayes' rule in its model, the belief at
every memory state is the exact posterior, in reality, of the state of the model that is the case.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`, `[DecidableEq Ω]`,
  `[DecidableEq Mem]`: `K` is a field; `K` is linearly ordered; sums and products in `K` respect the
  order strictly; the laws of waits of `D`; equality in `Ω` can be decided; equality in `Mem` can be
  decided
* `hG`, `hG'`, `hσ`, `hσ'`: `G.WF`; `G'.WF`; `σ.IsPolicyAtDraws G`; `σ'.IsPolicyAtDraws G'`
* `hσσ`: `∀ (e : S.E) (y : X), (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `Ω`, `φ`, `G`, `G'`, `h`, `see`, `see'`, `hs`: as in
  `CommutesOpen.onMind`, with a linearly ordered field `K`, `[WaitWF D]`, `[DecidableEq Ω]`
* `σ`, `σ'`: the policies in reality and in the model, with `hσσ`: `σ'` is the image of `σ`, and
  `hσ`, `hσ'`: they are policies at the draws; `hG`, `hG'`: both models are well formed
* `Mem`, `F`, `hF`: the memory states and the filter, which is Bayes' rule in the model
* `x₀`, `μ₀`, `h₀`: the start in reality, the memory there, and its belief: the image of `x₀`

The result is `IsBeliefAt` in reality with the memory, for the image of the state. -/
theorem CommutesOpen.filter_exact {Mem : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq Ω] [DecidableEq Mem] (h : φ.CommutesOpen G G') {see : Sensor S X Ω}
    {see' : Sensor S' X' Ω} (hs : φ.ReadsImage see see')
    (hσσ : ∀ e y, (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp)
    (hG : G.WF) (hG' : G'.WF) (hσ : σ.IsPolicyAtDraws G) (hσ' : σ'.IsPolicyAtDraws G')
    (F : Filter Ω Mem K X') (hF : F.IsBayes G' σ' see') (x₀ : X) (μ₀ : Mem)
    (h₀ : IsPosteriorOf (F.bel μ₀).toFinsupp (Meas.pure (φ.st x₀))) :
    IsBeliefAt (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀) Prod.snd
      (fun z => φ.st z.1) F.bel :=
  (((h.onMind hs F.upd).commutes (σ := fun e z => σ e z.1) (σ' := fun e z => σ' e z.1)
      fun e z => hσσ e z.1).isBeliefAt_iff (withMind_rankLaw G _ _ hG.rank_lt)
    (withMind_rankLaw G' _ _ hG'.rank_lt) (fun e z a ha => hσ.onMenu e z.1 a ha)
    (fun e z a ha => hσ'.onMenu e z.1 a ha) Prod.snd Prod.fst F.bel (x₀, μ₀)).1
    (F.exact G' σ' see' hG' hσ' hF (φ.st x₀) μ₀ h₀)

end InterpMap

/-! ### A sensor that reads what the model leaves out -/

namespace NoisySensor

/-- the signature: one mover with one event type, one action and no information -/
abbrev sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- reality: one move, then it is warm or cold (the first flag), and a thermometer shows warm or
cold (the second flag); it is right with probability 3/4 -/
def reality : EventGameForm sig (Option (Bool × Bool)) ℚ where
  info := fun _ _ => ()
  pre := fun x => if x = none then ⟨[(((), none), 1)]⟩ else ⟨[]⟩
  land := fun _ _ _ => ⟨[(some (true, true), 3 / 8), (some (true, false), 1 / 8),
    (some (false, true), 1 / 8), (some (false, false), 3 / 8)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => if x = none then 1 else 0

/-- the model: the same without the thermometer -/
def model : EventGameForm sig (Option Bool) ℚ where
  info := fun _ _ => ()
  pre := fun x => if x = none then ⟨[(((), none), 1)]⟩ else ⟨[]⟩
  land := fun _ _ _ => ⟨[(some true, 1 / 2), (some false, 1 / 2)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => if x = none then 1 else 0

/-- the interpretation map forgets the thermometer -/
def drop : InterpMap sig sig (Option (Bool × Bool)) (Option Bool) := ⟨Option.map Prod.fst, id, id⟩

/-- the one policy, on any states (`X`: the states)

* `X`: the states -/
def act (X : Type) : StatePolicy sig X ℚ := fun _ _ => FinDist.pure ()

/-- the sensor reads the thermometer -/
def thermo : Sensor sig (Option (Bool × Bool)) Bool := fun _ _ _ x => (x.map Prod.snd).getD false

/-- the posterior in reality after the reading "warm": it is warm with probability 3/4 -/
def post : FinDist ℚ (Option (Bool × Bool)) :=
  ⟨[(some (true, true), 3 / 4), (some (false, true), 1 / 4)]⟩

/-- the map commutes with the open dynamics: leaving out the thermometer is exact -/
theorem drop_commutes : drop.CommutesOpen reality model where
  pre x := by cases x <;> simp [reality, model, drop, FinDist.toFinsupp, FinDist.expect, Meas.map]
  land _ _ _ := by
    simp only [reality, model, drop, FinDist.toFinsupp, FinDist.expect, Meas.map, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Finsupp.smul_single, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, smul_eq_mul, add_zero, Option.map_some]
    rw [← add_assoc, ← Finsupp.single_add, ← Finsupp.single_add]
    norm_num
  term x := by cases x <;> rfl
  wp _ _ := rfl
  hold _ := rfl

/-- **the counterexample**: `post` is the exact posterior in reality after the reading "warm", but
its image is no posterior in the model after this reading, whichever sensor `see'` the model has,
unless the reading has probability 0 there.  The model's readings are functions of its states, and
the thermometer's error is in none of them.

* `see'`: the sensor of the model
* `hm`: the reading has a positive probability in the model

The result is the pair of the two statements. -/
theorem posterior_ne (see' : Sensor sig (Option Bool) Bool)
    (hm : (fwd model (act _) see' (FinDist.pure none) [true]).mass ≠ 0) :
    IsPosteriorOf post.toFinsupp
        (fwd reality (act _) thermo (FinDist.pure none) [true]).toFinsupp ∧
      ¬ IsPosteriorOf (Meas.map drop.st post.toFinsupp)
        (fwd model (act _) see' (FinDist.pure none) [true]).toFinsupp := by
  refine ⟨isPosteriorOf_of_B (by decide +kernel), fun h => ?_⟩
  have h1 := h (some true)
  rw [← FinDist.toFinsupp_map, FinDist.mass_toFinsupp, FinDist.toFinsupp_apply,
    FinDist.toFinsupp_apply, show (post.map drop.st).weight (some true) = 3 / 4 by
      decide +kernel] at h1
  revert hm h1
  cases ha : see' () none () (some true) <;> cases hb : see' () none () (some false) <;>
    simp [fwd, bayesStep, EventGameForm.moveLaw, model, act, FinDist.pure, FinDist.bind,
      FinDist.map, FinDist.filter, FinDist.mass, FinDist.weight,
      Sensor.ofMove, ha, hb] <;> norm_num

end NoisySensor
end SafeAgents

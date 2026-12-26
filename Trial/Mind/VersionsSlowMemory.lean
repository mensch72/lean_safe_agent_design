import SafeAgents.Mind.BeliefFactor
import SafeAgents.Mind.BeliefMarkov
import SafeAgents.Mind.InferenceOcc
import SafeAgents.Models.Discount

/-!
# Remembering takes time

In the present definition the memory of an AI player stands beside the world and is read in no time.
Here a player looks into the memory before each own move, and this takes time, so what comes later
counts less: each own move gets a further factor `slow μ`, which depends on the content `μ`
(`slowValue`; with `slow = 1` it is the present value).

* If looking takes no time, a finer memory never does harm: whatever can be got with the coarser one
  can be got with the finer one, too (`finer_never_worse`).
* If it takes time, more memory can lower the best value (`Recall.more_memory_worse`): a hint says
  which of two buttons is right.  Without memory each policy gets 1/2.  With a memory for the hint
  the best policy gets 1 if looking is free, and at most 1/3 if a look costs the factor 1/3.
-/

namespace SafeAgents.Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem Mem' : Type}

section General

variable [Field K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (own : S.M → Bool)
  (w cm κ : Move S X → K) (cont : X → K)

/-- **The value if looking into the memory takes time.**

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the perceptions and the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `G`: the world
* `see`: what is perceived of each move
* `own`: the player who looks into the memory before each own move
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `upd`: the update of the memory
* `slow`: the factor for the time that a look takes, for each content
* `pol`: the policy of all players for each content of the memory

The result is a number for each state and content. -/
noncomputable def slowValue (upd : Mem → Ω → Mem) (slow : Mem → K) (pol : Mem → StatePolicy S X K) :
    X × Mem → K :=
  (withMind G see upd).linValue
    (fun m => (if own (S.owner m.e) then slow m.src.2 else 1) * w m.forget)
    (fun e z => pol z.2 e z.1) (fun m => cm m.forget) (fun m => κ m.forget) fun z => cont z.1

variable {G}

/-- The value one move ahead.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the perceptions and the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `G`: the world
* `see`: what is perceived of each move
* `own`: the player who looks into the memory before each own move
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `hG`: the hypothesis that the rank falls
* `upd`: the update of the memory
* `slow`: the factor for the time that a look takes
* `pol`: the policy for each content
* `hpol`: the hypothesis that it stays on the menus
* `x`, `μ`: the state and the content

The result is the value of the end plus the mean over the next move in the world. -/
theorem slowValue_eq (hG : G.RankLaw) (upd : Mem → Ω → Mem) (slow : Mem → K)
    (pol : Mem → StatePolicy S X K) (hpol : ∀ μ, (pol μ).OnMenu G) (x : X) (μ : Mem) :
    slowValue G see own w cm κ cont upd slow pol (x, μ) = (if G.isTerminal x then cont x else 0)
      + (G.moveLaw (pol μ) x).expect fun m => (if own (S.owner m.e) then slow μ else 1) * w m
          * (cm m + κ m * slowValue G see own w cm κ cont upd slow pol
              (m.dst, upd μ (see.ofMove m))) := by
  have hon : StatePolicy.OnMenu (fun e z => pol z.2 e z.1) (withMind G see upd) :=
    fun e z a ha => hpol z.2 e z.1 a ha
  rw [slowValue, linValue_eq _ (withMind_rankLaw G see upd hG) _ _ hon, moveLawAt,
    FinDist.expect_reweight, moveLaw_withMind, FinDist.expect_map]
  congr 1
  rw [show (withMind G see upd).isTerminal (x, μ) = G.isTerminal x from by
    simp [withMind, EventGameForm.augment, EventGameForm.isTerminal, FinDist.map]]

/-- **Without delay a finer memory never does harm.**  If the coarser memory can be read off from
the finer one, and looking takes alike long, each policy of the coarser one is a policy of the finer
one with the same value.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`, `Mem'`: the signature, the states, the scalars, the laws of
  waiting times, the perceptions, the contents of the memory and the contents of the finer memory
* `[Field K]`: the arithmetic of the scalars
* `G`: the world
* `see`: what is perceived of each move
* `own`: the player who looks into the memory before each own move
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `hG`: the hypothesis that the rank falls
* `upd`, `upd'`: the updates of the coarser and the finer memory
* `g`: what the finer memory tells about the coarser one
* `hg`: the hypothesis that this stays so after each perception
* `slow`: the factor for a look into the coarser memory; 1 if looking takes no time
* `pol`: the policy for each content of the coarser memory
* `hpol`: the hypothesis that it stays on the menus
* `x`, `μ`: the state and the content of the finer memory

The result is the equality of the two values. -/
theorem finer_never_worse (hG : G.RankLaw) (upd : Mem → Ω → Mem) (upd' : Mem' → Ω → Mem')
    (g : Mem' → Mem) (hg : ∀ μ ω, g (upd' μ ω) = upd (g μ) ω) (slow : Mem → K)
    (pol : Mem → StatePolicy S X K) (hpol : ∀ μ, (pol μ).OnMenu G) (x : X) (μ : Mem') :
    slowValue G see own w cm κ cont upd' (fun μ => slow (g μ)) (fun μ => pol (g μ)) (x, μ)
      = slowValue G see own w cm κ cont upd slow pol (x, g μ) := by
  revert x μ
  refine rank_induction G hG _ fun x ih μ => ?_
  rw [slowValue_eq see own w cm κ cont hG upd' _ _ fun μ => hpol (g μ),
    slowValue_eq see own w cm κ cont hG upd _ _ hpol]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp h0 => ?_
  have hm := G.moveLaw_charges (hpol (g μ)) ⟨p.2, hp, h0⟩
  rw [ih p.1 hm.2.1 hm.1, hg]

end General

/-! ## A hint and two buttons -/

namespace Recall

/-- The states: the start, after the hint, and the end, with the information whether the right
button was pressed. -/
inductive St
  /-- the start -/
  | start
  /-- After the hint.

  * `θ`: the right button -/
  | hinted (θ : Bool)
  /-- The end.

  * `right`: whether the right button was pressed -/
  | done (right : Bool)

/-- Two players: chance (`false`) shows the hint, the robot (`true`) presses one of two buttons. -/
def sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind := fun i => if i then .player else .chance
  owner := fun e => e
  menu := fun e _ => if e then [true, false] else [true]

/-- The world: the hint names one of the buttons, each with chance 1/2, and it is always right. -/
def world : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .start => FinDist.pure (false, .start)
    | .hinted θ => FinDist.pure (true, .hinted θ)
    | .done _ => ⟨[]⟩
  land := fun _ y a => match y with
    | .start => ⟨[(.hinted true, 1 / 2), (.hinted false, 1 / 2)]⟩
    | .hinted θ => FinDist.pure (.done (θ == a))
    | .done r => FinDist.pure (.done r)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | .start => 2
    | .hinted _ => 1
    | .done _ => 0

/-- The robot perceives the hint and nothing else. -/
def hint : Sensor sig St (Option Bool) := fun _ _ _ x' => match x' with
  | .hinted θ => some θ
  | _ => none

/-- The value of an end: 1 for the right button.

The argument is the state; the result is the number. -/
def worth : St → ℚ
  | .done r => if r then 1 else 0
  | _ => 0

/-- What the robot does with its memory: the hint comes in any case.

* `Mem`: the contents of the memory
* `lot`: the law of the button for each content of the memory
* `μ`: the content of the memory

The result is the policy of both players for each content. -/
def press {Mem : Type} (lot : Mem → FinDist ℚ Bool) (μ : Mem) : StatePolicy sig St ℚ :=
  fun e _ => match (e : Bool) with
    | true => lot μ
    | false => FinDist.pure true

/-- The rank falls with each move. -/
theorem world_rankLaw : world.RankLaw := by
  rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h2⟩
  rcases x with _ | θ | r
  · obtain rfl : y = St.start := congrArg Prod.snd (FinDist.Charges.of_pure h1)
    obtain ⟨q, hq, -⟩ := h2
    have : x' = .hinted true ∨ x' = .hinted false := by
      have := List.mem_map_of_mem (f := Prod.fst) hq
      simpa [world] using this
    rcases this with rfl | rfl <;> simp [world]
  · obtain rfl : y = St.hinted θ := congrArg Prod.snd (FinDist.Charges.of_pure h1)
    rw [FinDist.Charges.of_pure h2]; simp [world]
  · obtain ⟨q, hq, -⟩ := h1; exact absurd hq List.not_mem_nil

/-- The value of a way to use a memory, written out.

* `Mem`: the contents of the memory
* `upd`: the update of the memory
* `slow`: the factor for a look
* `lot`: the law of the button for each content
* `μ`: the content at the start

The result is the mean over the two hints of the factor times the chance of the right button. -/
theorem value_eq {Mem : Type} (upd : Mem → Option Bool → Mem) (slow : Mem → ℚ)
    (lot : Mem → FinDist ℚ Bool) (μ : Mem) :
    slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth upd slow (press lot)
        (.start, μ)
      = 1 / 2 * (slow (upd μ (some true)) * (lot (upd μ (some true))).expect
            fun a => if true == a then 1 else 0)
        + 1 / 2 * (slow (upd μ (some false)) * (lot (upd μ (some false))).expect
            fun a => if false == a then 1 else 0) := by
  have hon : ∀ μ, (press lot μ).OnMenu world := fun μ e y a ha => by
    change Bool at e a
    cases e
    · rw [FinDist.Charges.of_pure ha]; exact .head _
    · cases a
      exacts [.tail _ (.head _), .head _]
  have hv := slowValue_eq hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth world_rankLaw upd
    slow (press lot) hon
  have h0 : ∀ r μ, slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth upd slow
      (press lot) (.done r, μ) = if r then 1 else 0 := fun r μ => by
    rw [hv]; simp [world, EventGameForm.isTerminal, EventGameForm.moveLaw, FinDist.bind,
      FinDist.expect, worth]
  have h1 : ∀ θ μ, slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth upd slow
      (press lot) (.hinted θ, μ) = slow μ * (lot μ).expect fun a => if θ == a then 1 else 0 :=
    fun θ μ => by
      rw [hv, expect_moveLaw_eq]
      refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true)
        (FinDist.expect_pure _ _)).trans ?_
      rw [zero_add, ← smul_eq_mul, ← FD.expect_smul_fun]
      refine congrArg _ (funext fun a => (FinDist.expect_pure _ _).trans ?_)
      simp only [h0]
      simp [sig]
  rw [hv, expect_moveLaw_eq]
  refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true) (FinDist.expect_pure _ _)).trans ?_
  have hs : ∀ f : St → ℚ, (world.land false .start true).expect f
      = 1 / 2 * f (.hinted true) + 1 / 2 * f (.hinted false) := fun f => by
    simp [world, FinDist.expect]
  refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((hs _).trans ?_))
  simp only [h1]
  simp [sig, hint, Sensor.ofMove]

/-- **More memory can lower the best value if looking takes time.**

The result is that, first, every policy without memory gets 1/2; second, with a memory that keeps
the hint and is read in no time, some policy gets 1; third, if each look into this memory costs the
factor 1/3, every policy gets at most 1/3. -/
theorem more_memory_worse :
    (∀ lot : Unit → FinDist ℚ Bool, (∀ μ, (lot μ).IsProb) →
      slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth (fun _ _ => ())
        (fun _ => 1) (press lot) (.start, ()) = 1 / 2) ∧
    (∃ lot : Option Bool → FinDist ℚ Bool, (∀ μ, (lot μ).IsProb) ∧
      slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth (fun _ ω => ω)
        (fun _ => 1) (press lot) (.start, none) = 1) ∧
    ∀ lot : Option Bool → FinDist ℚ Bool, (∀ μ, (lot μ).IsProb) →
      slowValue world hint id (fun _ => 1) (fun _ => 0) (fun _ => 1) worth (fun _ ω => ω)
        (fun _ => 1 / 3) (press lot) (.start, none) ≤ 1 / 3 := by
  have hle : ∀ (d : FinDist ℚ Bool) (θ : Bool), d.IsProb →
      (d.expect fun a => if θ == a then (1 : ℚ) else 0) ≤ 1 := fun d θ hd => by
    refine le_trans (b := d.expect fun _ => (1 : ℚ)) ?_
      ((FinDist.mass_eq_expect d).symm.trans hd.2).le
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
    exact Meas.expect_mono hd.1.toFinsupp fun a _ => by
      split_ifs <;> norm_num
  refine ⟨fun lot h => ?_, ⟨fun μ => FinDist.pure (μ.getD true),
    fun _ => FinDist.isProb_pure _, ?_⟩, fun lot h => ?_⟩
  · rw [value_eq, one_mul, one_mul, ← mul_add, ← FinDist.expect_add_fun]
    have : ((lot ()).expect fun a => (if true == a then (1 : ℚ) else 0)
        + if false == a then 1 else 0) = 1 := by
      refine Eq.trans ?_ ((FinDist.mass_eq_expect _).symm.trans (h ()).2)
      exact congrArg _ (funext fun a => by cases a <;> simp)
    rw [this, mul_one]
  · rw [value_eq]; norm_num
  · rw [value_eq]
    have h1 := hle _ true (h (some true))
    have h2 := hle _ false (h (some false))
    linarith

end Recall

end SafeAgents.Mind

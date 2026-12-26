import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Power.Axioms.Realise
import Trial.Power.Axioms.SumForm
import Trial.Steer.StrategicJoint
import Trial.Steer.StrategicJointPrev

/-!
# Trial: the overseer as the player of a power model (plan task 4.5, part (A))

Observation 1 of the steerability note: the axioms for individual power speak of one player with a
goal-conditioned policy, goals that are events, and fixed policies of all others, so they apply to
the overseer whose goals are the behaviour goals of a robot `r`, and give `S⁺_r`.

* **The model** (`overseerModel`): one round, in which the overseer's action is one of its pure
  strategies and the next state is the outcome.  The goals are the cells of robot `r` and the goal
  of all states.  It lies in the domain of the power axioms (`overseerModel_adm`).
* **The capabilities** (`overseerModel_cap`): for every capability with the readings (C2a), (C3) and
  (C4a), the cell `c` has the capability of a success with probability `p(c)` in one round
  (`gacCurve C (p c)`), if the overseer plays a best strategy for each cell; there is one
  (`exists_bestResponse`).
* **The steerability** (`overseerModel_paperForm`): if individual power is `λ log₂ ∑_g (C^g)^ζ` on
  the domain (`IPPaperForm`) and a success with probability `x` in one round has the capability
  `γ x`, the power of the player is `λ log₂(1 + 2^(S⁺_r + ζ log₂ γ))` with `ζ′₊ = ζ > 1`.  So the
  axioms order the robots as `S⁺_r` does.  The capability and the individual power of the EMPO paper
  itself are the case `λ = 1` (`overseerModel_paper`).
* **The summand 1.**  The Round domain asks that every state lies in a goal of every player.  The
  start state, where the robot has not yet acted, lies in no cell (`overseerModel_start_uncovered`),
  so the cells alone are not a goal set of a model of this domain.  The goal of all states has
  capability 1 and gives the summand.  To get `S⁺_r` itself, the axioms have to be imposed on models
  that only satisfy weak coverage (`WeakCoverage`: a goal of positive capability at the start), as
  the cells do, since their capabilities add up to at least 1 (`one_le_sum_attCap`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {Str Ω : Type}

/-- **the overseer of a one-shot setting as the player of a power model**, with the cells of robot
`i` as goals.  The states are the start (`none`) and the outcomes; at the start the player chooses a
pure strategy, and the next state is drawn from its law.  The other agent of the model has a single
action.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `i`: the index of the robot
* `best`: the player's policy: the strategy, as a place in the list of `s`, that it plays for each
  goal; `none` is the goal of all states and `some j` the cell `j`

The result is a model of the Round domain with one player. -/
def overseerModel (s : StratSetting ℝ Str Ω) (i : ℕ)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length) :
    RoundModel 1 (Option Ω) Unit (Fin s.strats.length)
      (Option (Fin (s.robots.getD i []).length)) ℝ where
  terminal := Option.isSome
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => List.finRange s.strats.length
  trans := fun x _ as =>
    match x, as with
    | none, [a] => (s.law (s.strats.get a)).map some
    | _, _ => FinDist.zero
  rank := fun x => if x.isSome then 0 else 1
  goals := fun _ => none :: (List.finRange (s.robots.getD i []).length).map some
  target := fun g x =>
    match g, x with
    | none, _ => true
    | some _, none => false
    | some j, some ω => (s.robots.getD i []).get j ω
  cond := fun _ g _ => FinDist.pure [best g]
  joint := fun _ => FinDist.pure [best none]
  weight := countingWeight [none]

/-- **the model lies in the domain of the power axioms.**

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `best`: the player's policy

The result is that the model, with the only policy of the other agent, is an admissible pair of the
Round domain. -/
theorem overseerModel_adm (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length) :
    Adm (roundDomain ℝ) (overseerModel s i best) unitPolicy := by
  have hmenu : ∀ (a : Fin s.strats.length) (x : Option Ω),
      a ∈ (overseerModel s i best).humanMenu 0 x := fun a _ => List.mem_finRange a
  have hj : ∀ a, (overseerModel s i best).toRoundForm.IsJoint fun _ => FinDist.pure [a] :=
    fun a => (overseerModel s i best).toRoundForm.isJoint_pure_singleton (a := fun _ => a)
      fun x _ => hmenu a x
  refine ⟨⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.ne_nil_of_mem (hmenu (best none) none), List.nodup_finRange _⟩, ?_, ?_⟩,
    fun _ => ?_, fun _ g _ => hj (best g), hj (best none),
    fun _ _ => ⟨none, by simp [overseerModel], rfl⟩⟩, unitPolicy_isPolicy _ fun _ => rfl⟩
  · rintro (_ | ω) hx ar _ as has
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | [a], _ => exact (hs.law_prob _ (List.get_mem _ a)).map some
    · simp [overseerModel] at hx
  · rintro (_ | ω) hx ar _ as has y hy
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | [a], _ =>
        obtain ⟨ω, -, rfl⟩ := FinDist.charges_map_iff.1 hy
        exact one_pos
    · simp [overseerModel] at hx
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map (Option.some_injective _)⟩

/-- **the start state lies in no cell**: the behaviour goals of the robot alone do not cover the
states of the model.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `i`: the index of the robot
* `best`: the player's policy
* `j`: a cell of robot `i`

The result is that the start is not in the goal of the cell `j`. -/
theorem overseerModel_start_uncovered (s : StratSetting ℝ Str Ω) (i : ℕ)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length)
    (j : Fin (s.robots.getD i []).length) :
    (overseerModel s i best).target (some j) none = false := rfl

/-- there is a policy of the overseer that plays a best strategy for each cell of the robot.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hne`: the hypothesis that `s` has a strategy
* `cells`: the cells

The result is a map `best` of the goals to the places of strategies with
`P_(best c)(c) = p(c)` for every cell `c`. -/
theorem exists_bestResponse (s : StratSetting ℝ Str Ω) (hne : s.strats ≠ [])
    (cells : List (Ω → Bool)) : ∃ best : Option (Fin cells.length) → Fin s.strats.length,
      ∀ j, s.prob (s.strats.get (best (some j))) (cells.get j) = s.attCap (cells.get j) := by
  have h : ∀ j : Fin cells.length, ∃ a : Fin s.strats.length,
      s.prob (s.strats.get a) (cells.get j) = s.attCap (cells.get j) := fun j => by
    obtain ⟨σ, hσ, h1⟩ := exists_cap_eq_prob s hne (cells.get j)
    obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hσ
    exact ⟨a, h1.symm⟩
  choose f hf using h
  exact ⟨fun g => g.elim ⟨0, List.length_pos_of_ne_nil hne⟩ f, hf⟩

/-- the law of the image of a probability under a map with two values.

* `Ω`: the outcomes (implicit)
* `X`: the values
* `d`: the finite weighted list
* `g`: the event on which the value is `a`
* `a`, `b`: the two values

The result is `w(g) δ_a + (w − w(g)) δ_b`, for `w` the mass and `w(g)` the mass of the event. -/
theorem toFinsupp_map_ite {X : Type} (d : FinDist ℝ Ω) (g : Ω → Bool) (a b : X) :
    (d.map fun ω => if g ω then a else b).toFinsupp
      = Finsupp.single a (d.filter g).mass + Finsupp.single b (d.mass - (d.filter g).mass) := by
  obtain ⟨l⟩ := d
  simp only [FinDist.toFinsupp, FinDist.expect, FinDist.map, FinDist.mass, FinDist.filter]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases hp : g p.1 = true
    · simp only [hp, ite_true, List.map_cons, List.sum_cons, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_add, add_sub_add_left_eq_sub, add_assoc]
    · simp only [hp, Bool.false_eq_true, ite_false, Finsupp.smul_single, smul_eq_mul, mul_one,
        add_sub_assoc, Finsupp.single_add]
      abel

variable {C : RoundGACObject ℝ}

/-- **the capability of a cell in the model** is that of a success with probability `p(c)` in one
round.

* `C`: the capability, an abstract object on the Round domain
* `h2`, `h3`, `h4`: the readings (C2a), (C3) and (C4a) of its axioms
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `best`: the player's policy
* `j`: the cell
* `hb`: the hypothesis that the player plays a best strategy for the cell `j`

The result is that the capability of `j` at the start is `gacCurve C (p(c_j))`. -/
theorem overseerModel_cap (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length)
    (j : Fin (s.robots.getD i []).length)
    (hb : s.prob (s.strats.get (best (some j))) ((s.robots.getD i []).get j)
      = s.attCap ((s.robots.getD i []).get j)) :
    C.val (overseerModel s i best) unitPolicy 0 (some j) none
      = gacCurve C (s.attCap ((s.robots.getD i []).get j)) := by
  have hσ := List.get_mem s.strats (best (some j))
  obtain ⟨hq0, hq1⟩ := cap_mem_unit s hs ((s.robots.getD i []).get j)
  let ψ : Option Ω → SuccSt := fun
    | none => .root
    | some ω => if (s.robots.getD i []).get j ω then .win else .lose
  refine (GACSim h2 h3 h4 (overseerModel_adm s hs i best) (succModel_adm hq0 hq1)
    (by simp [overseerModel]) (by simp [succModel]) (fun _ => True) ψ (fun x _ => ?_)
    (fun x _ => ?_) (fun x _ hx _ => ?_) (fun _ _ _ _ _ _ => trivial) none trivial).symm
  · rcases x with _ | ω
    · rfl
    · by_cases hc : (s.robots.getD i []).get j ω = true <;> simp only [ψ, hc] <;> rfl
  · rcases x with _ | ω
    · rfl
    · by_cases hc : (s.robots.getD i []).get j ω = true
      · simp only [ψ, hc, overseerModel, succModel]
        rfl
      · simp only [ψ, hc, overseerModel, succModel]
        rfl
  · rcases x with _ | ω
    · have h5 : ((overseerModel s i best).stepLaw unitPolicy
          ((overseerModel s i best).cond 0 (some j)) none).toFinsupp
          = ((s.law (s.strats.get (best (some j)))).map some).toFinsupp :=
        RoundForm.stepLaw_pure_toFinsupp (overseerModel s i best).toRoundForm ()
          ((overseerModel s i best).cond 0 (some j)) [best (some j)] none rfl
      have h6 : ((s.law (s.strats.get (best (some j)))).map some).map ψ
          = (s.law (s.strats.get (best (some j)))).map fun ω =>
              if (s.robots.getD i []).get j ω then SuccSt.win else SuccSt.lose := by
        rw [FinDist.map, FinDist.map, FinDist.map, List.map_map]
        rfl
      rw [h5, ← FinDist.toFinsupp_map, h6, toFinsupp_map_ite, (hs.law_prob _ hσ).2]
      show _ = Finsupp.single SuccSt.win (s.prob _ _)
        + Finsupp.single SuccSt.lose (1 - s.prob _ _)
      rw [hb]
      exact succModel_stepLaw _
    · simp [overseerModel] at hx

/-- **the power of the player in the model, for every additive form**: the sum runs over the goal of
all states, with capability 1, and the cells.

* `C`, `h2`, `h3`, `h4`: as in `overseerModel_cap`
* `I`: individual power, an abstract object on the Round domain
* `f`, `F`: the inner and the outer function of its form
* `hI`: the hypothesis `I_h = F (∑_g f (C^g))` on the domain
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `best`: the player's policy
* `hb`: the hypothesis that the player plays a best strategy for each cell

The result is `I = F (f 1 + ∑_c f (gacCurve C (p c)))` at the start. -/
theorem overseerModel_sumForm {I : RoundIPObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ)) {f F : ℝ → ℝ}
    (hI : IPSumForm C I (roundDomain ℝ) f F) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length)
    (hb : ∀ j, s.prob (s.strats.get (best (some j))) ((s.robots.getD i []).get j)
      = s.attCap ((s.robots.getD i []).get j)) :
    I.val (overseerModel s i best) unitPolicy 0 none
      = F (f 1 + ((s.robots.getD i []).map fun c => f (gacCurve C (s.attCap c))).sum) := by
  have hadm := overseerModel_adm s hs i best
  have h5 : C.val (overseerModel s i best) unitPolicy 0 none none = 1 :=
    gac_target h3 hadm (by simp [overseerModel]) rfl
  have h6 : (List.finRange (s.robots.getD i []).length).map
      (fun j => f (C.val (overseerModel s i best) unitPolicy 0 (some j) none))
      = (s.robots.getD i []).map fun c => f (gacCurve C (s.attCap c)) := by
    rw [List.map_congr_left fun j _ =>
      congrArg f (overseerModel_cap h2 h3 h4 s hs i best j (hb j))]
    conv_rhs => rw [← List.map_get_finRange (s.robots.getD i []), List.map_map]
    rfl
  have h7 : (overseerModel s i best).goals 0
      = none :: (List.finRange (s.robots.getD i []).length).map some := rfl
  rw [hI _ _ _ _ hadm, h7, List.map_cons, List.sum_cons, h5, List.map_map, ← h6]
  rfl

/-- **the power of the player in the model, for the form `λ log₂ ∑_g (C^g)^ζ`**.

* `C`, `h2`, `h3`, `h4`: as in `overseerModel_cap`
* `I`: individual power, an abstract object on the Round domain
* `lam`: the factor `λ`
* `ζ`: the exponent
* `hζ`: the hypothesis `0 < ζ`
* `hI`: the hypothesis `I_h = λ log₂ ∑_g (C^g)^ζ` on the domain
* `γ`: the discount factor of one round
* `hγ`: the hypothesis `0 < γ`
* `hC`: the hypothesis that a success with probability `x` in one round has the capability `γ x`
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `best`: the player's policy
* `hb`: the hypothesis that the player plays a best strategy for each cell

The result is `I = λ log₂(1 + 2^(S⁺_i + ζ log₂ γ))` at the start, with `ζ′₊ = ζ`. -/
theorem overseerModel_power {I : RoundIPObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ)) (lam ζ : ℝ) (hζ : 0 < ζ)
    (hI : IPSumForm C I (roundDomain ℝ) (fun x => x ^ ζ) fun y => lam * Real.logb 2 y) (γ : ℝ)
    (hγ : 0 < γ) (hC : ∀ x, 0 ≤ x → x ≤ 1 → gacCurve C x = γ * x) (s : StratSetting ℝ Str Ω)
    (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length)
    (hb : ∀ j, s.prob (s.strats.get (best (some j))) ((s.robots.getD i []).get j)
      = s.attCap ((s.robots.getD i []).get j)) :
    I.val (overseerModel s i best) unitPolicy 0 none
      = lam * Real.logb 2 (1 + 2 ^ (attSteer ζ s i + ζ * Real.logb 2 γ)) := by
  have h5 := (attSum_pos_of_wfSupp ζ hζ.ne' s hs).1 _ (getD_mem_of_lt_length s.robots [] i hi)
  have h6 : ((s.robots.getD i []).map fun c => gacCurve C (s.attCap c) ^ ζ).sum
      = γ ^ ζ * ((s.robots.getD i []).map fun c => s.attCap c ^ ζ).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    have h7 : 0 ≤ s.attCap c := (cap_mem_unit s hs c).1
    rw [hC (s.attCap c) h7 (cap_mem_unit s hs c).2, Real.mul_rpow hγ.le h7]
  have h8 : (2 : ℝ) ^ attSteer ζ s i = ((s.robots.getD i []).map fun c => s.attCap c ^ ζ).sum := by
    rw [attSteer, steerAtt, List.map_map]
    exact Real.rpow_logb two_pos (by norm_num) h5
  rw [overseerModel_sumForm h2 h3 h4 @hI s hs i best hb]
  show lam * Real.logb 2 ((1 : ℝ) ^ ζ + _) = _
  rw [Real.one_rpow, h6, Real.rpow_add two_pos, h8, ← Real.logb_rpow_eq_mul_logb_of_pos hγ,
    Real.rpow_logb two_pos (by norm_num) (Real.rpow_pos_of_pos hγ ζ), mul_comm (γ ^ ζ)]

/-- **Observation 1 for one robot**: if individual power has the form of the note on the domain of
its axioms, then the power of the overseer with the behaviour goals of robot `i` is an increasing
function of `S⁺_i`, the same for all settings.

* `C`, `h2`, `h3`, `h4`: as in `overseerModel_cap`
* `I`: individual power, an abstract object on the Round domain
* `hI`: the hypothesis `I_h = λ log₂ ∑_g (C^g)^ζ` on the domain for some `λ > 0` and `ζ > 1`
* `γ`: the discount factor of one round
* `hγ`: the hypothesis `0 < γ`
* `hC`: the hypothesis that a success with probability `x` in one round has the capability `γ x`

The result is `λ > 0` and `ζ > 1` such that `I = λ log₂(1 + 2^(S⁺_i + ζ log₂ γ))`, with
`ζ′₊ = ζ`, for every setting that satisfies its laws at the outcomes that occur, every robot `i` and
every policy of the overseer that plays a best strategy for each cell; and this function of `S⁺_i`
is strictly increasing. -/
theorem overseerModel_paperForm {I : RoundIPObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (hI : IPPaperForm C I (roundDomain ℝ)) (γ : ℝ) (hγ : 0 < γ)
    (hC : ∀ x, 0 ≤ x → x ≤ 1 → gacCurve C x = γ * x) :
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧
      (∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp → ∀ i < s.robots.length,
        ∀ best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length,
          (∀ j, s.prob (s.strats.get (best (some j))) ((s.robots.getD i []).get j)
            = s.attCap ((s.robots.getD i []).get j)) →
          I.val (overseerModel s i best) unitPolicy 0 none
            = lam * Real.logb 2 (1 + 2 ^ (attSteer ζ s i + ζ * Real.logb 2 γ))) ∧
      StrictMono fun v : ℝ => lam * Real.logb 2 (1 + 2 ^ (v + ζ * Real.logb 2 γ)) := by
  obtain ⟨lam, ζ, h5, h6, h7⟩ := hI
  refine ⟨lam, ζ, h5, h6, fun Str Ω s hs i hi best hb =>
    overseerModel_power h2 h3 h4 lam ζ (by linarith) (fun M πr h x hM => h7 M πr h x hM) γ hγ hC s
      hs i hi best hb, fun v w hvw => mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
        (by positivity) ?_) h5⟩
  exact (add_lt_add_iff_left 1).2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))

/-- **Observation 1 for one robot, with the metrics of the EMPO paper**: its individual power
`I_h = log₂ ∑_g (C_h^g)^ζ` of the overseer with the behaviour goals of robot `i`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `γ`: the discount factor `γ_h` of the capability for one round
* `h0`, `h1`: the hypotheses `0 < γ` and `γ < 1`
* `ζ`: the exponent
* `hζ`: the hypothesis `0 < ζ`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `best`: the player's policy
* `hb`: the hypothesis that the player plays a best strategy for each cell

The result is `I = log₂(1 + 2^(S⁺_i + ζ log₂ γ))` at the start, with `ζ′₊ = ζ`. -/
theorem overseerModel_paper (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (ζ : ℝ) (hζ : 0 < ζ)
    (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (best : Option (Fin (s.robots.getD i []).length) → Fin s.strats.length)
    (hb : ∀ j, s.prob (s.strats.get (best (some j))) ((s.robots.getD i []).get j)
      = s.attCap ((s.robots.getD i []).get j)) :
    (paperIP γ ζ).val (overseerModel s i best) unitPolicy 0 none
      = Real.logb 2 (1 + 2 ^ (attSteer ζ s i + ζ * Real.logb 2 γ)) := by
  have h := overseerModel_power (C := paperC γ) (I := paperIP γ ζ) (paperC_axiomC2a h0)
    (paperC_axiomC3 h0.le h1) (paperC_axiomC4a h0.le h1.le) 1 ζ hζ
    (fun M πr h x _ => (one_mul _).symm) γ h0 (fun x _ _ => gacCurve_paperC γ x) s hs i hi best hb
  rwa [one_mul] at h

end Steerability

end SafeAgents

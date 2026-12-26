import Trial.AxiomPool.ChanceLemmas

/-!
# The pool of axioms: chance (trial, for review)

Axioms on lotteries, stated for every metric of long-term power, with numbers of humans, and first
verdicts. No axiom is required. `p` are the numbers of a metric: `ξ` over the humans, `η` over time,
`θ` over chance; the published note has `θ = η`. "Better" and "worse" say what the metric in
question does: its value is greater or smaller.

* `AxiomStatewise`: dominance outcome by outcome, up to who lives which life.
* `AxiomMixing`: a common part of two lotteries does not matter.
* `AxiomFairCoin`, `AxiomFairCoinBetter`: letting a fair coin decide which of two equally large
  groups is worse off is not worse, or is better, than fixing it.

**Verdicts here.** The metric of the published note meets the first three for all its numbers
(`note_statewise`, `note_mixing`, `note_fairCoin`), and so do `humansTimeChance` and
`timeHumansChance` with any numbers. It fails the fourth (`note_not_fairCoinBetter`): each of the
first two axioms alone makes the coin exactly as good as fixing who, whatever the metric is
(`statewise_toss`, `mixing_toss`). The order `timeChanceHumans` and the axioms on a common fate, on
equal worlds and on groups side by side are in `ChanceHumans.lean`, with a table of all verdicts.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review: the
axioms, that is every definition whose name begins with `Axiom`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S T Ω X H : Type} {L : LongMetric}

/-! ### Outcome by outcome -/

/-- what the humans live through on a course: each player with the course of its powers.

* `S`: the situations (implicit)
* `m`: the population of lives
* `c`: the course

The result is a population of courses of powers. -/
def streamsOn (m : Population (S → ℝ)) (c : Course S) : Population (Course ℝ) :=
  m.map fun q => (q.1, c.map q.2)

/-- **Dominance outcome by outcome, with anonymity**: if what happens is at least as good in every
outcome, up to who lives which life, then the prospect is at least as good. Reading: "up to who
lives which life" means that equally many humans live through each course of powers.

* `L`: the metric

In the statement `ν` is the law of the outcome `a`, `f a` and `g a` are the courses in the two
worlds, `m` and `n` the lives in them, and `n'` are the lives of the second world after humans have
changed places in the outcome `a`. The result is a proposition; it excludes `timeChanceHumans` with
`ξ ≠ θ`. -/
def AxiomStatewise (L : LongMetric) : Prop := ∀ (Ω S T : Type) (ν : Meas ℝ Ω) (f : Ω → Course S)
  (g : Ω → Course T) (m : Population (S → ℝ)) (n : Population (T → ℝ)), ν.IsProb →
  (∀ a ∈ ν.support, (f a).Ok ∧ (g a).Ok) → Peopled m → Peopled n →
  (∀ a ∈ ν.support, ∃ n' : Population (T → ℝ), Peopled n' ∧
    humans (streamsOn n' (g a)) = humans (streamsOn n (g a)) ∧
    L T (Meas.pure (g a)) n' ≤ L S (Meas.pure (f a)) m) →
  L T (Meas.map g ν) n ≤ L S (Meas.map f ν) m

/-- **A common part of two lotteries does not matter**: two prospects compare in the same way after
both are mixed with the same third prospect.

* `L`: the metric

In the statement `t` is the chance of the parts that differ, `μ` and `ν` are these parts and `lam`
is the common part. The result is a proposition; it excludes `timeChanceHumans` with `ξ ≠ θ`. -/
def AxiomMixing (L : LongMetric) : Prop := ∀ (S : Type) (m : Population (S → ℝ))
  (μ ν lam : Prospect S) (t : ℝ), Peopled m → μ.Ok → ν.Ok → lam.Ok → 0 < t → t ≤ 1 →
  (L S (mixLaw t ν lam) m ≤ L S (mixLaw t μ lam) m ↔ L S ν m ≤ L S μ m)

/-- on a sure course the metric reads only how many humans live through which course of powers.

* `L`: the metric

The result is a proposition. -/
def SureStreams (L : LongMetric) : Prop := ∀ (S : Type) (c : Course S) (m n : Population (S → ℝ)),
  humans (streamsOn m c) = humans (streamsOn n c) → L S (Meas.pure c) m = L S (Meas.pure c) n

/-- the first value of a course of powers.

* the last argument: the course

* `S`: the situations (implicit)

The result is a real. -/
def Course.head : Course S → S
  | .stay s => s
  | .move _ s _ => s

/-- a course without its first stay; the last stay remains.

* the last argument: the course

* `S`: the situations (implicit)

The result is a course. -/
def Course.tail : Course S → Course S
  | .stay s => .stay s
  | .move _ _ c => c

/-- first over the humans, on a sure course.

* `S`: the situations (implicit)
* `p`, `c`, `m`: the numbers, the course and the population

The result is the step over time of the step over the humans. -/
theorem htc_pure (p : Exps) (c : Course S) (m : Population (S → ℝ)) :
    humansTimeChance p S (Meas.pure c) m =
      overTime p.η p.r p.κ (fun s => overHumans p.ξ (profile m s)) c :=
  overChance_sure p.θ_pos.ne' c _

/-- first over time, then over the humans, on a sure course.

* `S`: the situations (implicit)
* `p`, `c`, `m`: the numbers, the course and the population

The result is the step over the humans of the step over time. -/
theorem thc_pure (p : Exps) (c : Course S) (m : Population (S → ℝ)) :
    timeHumansChance p S (Meas.pure c) m =
      overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  rw [timeHumansChance, overChance_sure p.θ_pos.ne']

/-- first over the humans: on a sure course only what the humans live through counts.

* `p`: the numbers

The result is `SureStreams`. -/
theorem htc_sureStreams (p : Exps) : SureStreams (humansTimeChance p) := fun S c m n h => by
  rw [htc_pure, htc_pure]
  refine congrArg (levelL p.η) ?_
  induction c with
  | stay s =>
    have e := overHumans_congr p.ξ h Course.head
    rw [streamsOn, streamsOn, Multiset.map_map, Multiset.map_map] at e
    exact congrArg (fun z => p.κ * lowOf p.η z) e
  | move d s c ih =>
    have e := overHumans_congr p.ξ h Course.head
    rw [streamsOn, streamsOn, Multiset.map_map, Multiset.map_map] at e
    have h' : humans (streamsOn m c) = humans (streamsOn n c) := by
      have e' := congrArg (Meas.map Course.tail) h
      rw [← humans_map, ← humans_map, streamsOn, streamsOn, Multiset.map_map,
        Multiset.map_map] at e'
      exact e'
    exact congrArg₂ (fun z w => p.κ * (1 - discExp p.r d) * lowOf p.η z + discExp p.r d * w) e
      (ih h')

/-- first over time, then over the humans: on a sure course only what they live through counts.

* `p`: the numbers

The result is `SureStreams`. -/
theorem thc_sureStreams (p : Exps) : SureStreams (timeHumansChance p) := fun S c m n h => by
  have e := overHumans_congr p.ξ h (overTime p.η p.r p.κ fun z => z)
  rw [streamsOn, streamsOn, Multiset.map_map, Multiset.map_map] at e
  have k : ∀ x : S → ℝ, overTime p.η p.r p.κ (fun z => z) (c.map x) = overTime p.η p.r p.κ x c :=
    fun x => congrArg (levelL p.η) (total_map x _ c)
  rw [thc_pure, thc_pure]
  simpa only [Function.comp_def, k] using e

/-- a metric that takes the step over chance last meets dominance outcome by outcome.

* `L`: the metric (implicit)
* `hθ`, `hs`: `0 < θ`; `Pool.SureStreams L`
* `θ`: the exponent over chance (implicit), `hθ`: positive
* `hL`: chance comes last; `hs`: on a sure course only what the humans live through counts

The result is `AxiomStatewise L`. -/
theorem ChanceLast.statewise {θ : ℝ} (hθ : 0 < θ) (hL : ChanceLast θ L) (hs : SureStreams L) :
    AxiomStatewise L := fun Ω S T ν f g m n hν _ _ _ h => by
  rw [hL T, hL S, overChance_map, overChance_map]
  refine overChance_mono hθ hν fun a ha => ?_
  obtain ⟨n', _, e, h'⟩ := h a ha
  exact (hs T (g a) n' n e).symm.le.trans h'

/-- a metric that takes the step over chance last ignores a common part of two lotteries.

* `L`: the metric (implicit)
* `hθ`: `0 < θ`
* `θ`: the exponent over chance (implicit), `hθ`: positive
* `hL`: chance comes last

The result is `AxiomMixing L`. -/
theorem ChanceLast.mixing {θ : ℝ} (hθ : 0 < θ) (hL : ChanceLast θ L) : AxiomMixing L :=
  fun S m μ ν lam t _ hμ hν hl h0 h1 => by
  have e : ∀ {μ : Prospect S}, μ.Ok → lowOf θ (L S (mixLaw t μ lam) m) =
      t * lowOf θ (L S μ m) + (1 - t) * lowOf θ (L S lam m) := fun {μ} hμ => by
    rw [hL S (mixLaw t μ lam), hL S μ, hL S lam,
      lowOf_overChance hθ.ne' (ok_mix hμ hl h0.le h1).prob,
      expect_mix, lowOf_overChance hθ.ne' hμ.prob, lowOf_overChance hθ.ne' hl.prob]
  rw [← low_le_iff hθ, e hμ, e hν, add_le_add_iff_right, mul_le_mul_iff_right₀ h0, low_le_iff hθ]

/-- one situation that lasts for ever is a prospect.

* `S`: the situations (implicit)
* `s`: the situation

The result is `Prospect.Ok`. -/
theorem ok_stay (s : S) : Prospect.Ok (Meas.pure (.stay s) : Prospect S) :=
  ok_pure (c := .stay s) trivial

/-! ### A fair coin decides who is worse off -/

/-- the life `x` if the coin shows heads, else the life `y`.

* `S`: the situations (implicit)
* `x`, `y`: the two lives
* `a`: the coin and the situation

The result is a power. -/
def turn (x y : S → ℝ) (a : Bool × S) : ℝ := bif a.1 then x a.2 else y a.2

/-- a prospect with a fair coin that is thrown beside it.

* `S`: the situations (implicit)
* `μ`: the prospect

The result is a prospect on pairs of the coin and the situation. -/
noncomputable def coinBeside (μ : Prospect S) : Prospect (Bool × S) :=
  mixLaw (1 / 2) (relabel (Prod.mk true) μ) (relabel (Prod.mk false) μ)

/-- two groups of `ω` humans each with the lives `x` and `y`, and others.

* `S`: the situations (implicit)
* `ω`: the number of humans of each group
* `x`, `y`: the lives of the two groups
* `m`: the others

The result is a population. -/
def duo (ω : ℝ) (x y : S → ℝ) (m : Population (S → ℝ)) : Population (S → ℝ) :=
  (ω, x) ::ₘ (ω, y) ::ₘ m

/-- **A fair coin is not worse than fixing who is worse off**: of two groups of equally many humans
one must have the worse life `x` and the other the life `y`; it is not worse to let a fair coin
decide. Reading: "not worse", and "the worse life" as the metric ranks them for one human alone.

* `L`: the metric

The result is a proposition; it excludes `timeChanceHumans` with `ξ < θ`. The strict reading,
`AxiomFairCoinBetter`, fails for the metric of the published note (`note_not_fairCoinBetter`). -/
def AxiomFairCoin (L : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S) (ω : ℝ) (x y : S → ℝ)
  (m : Population (S → ℝ)), μ.Ok → 0 < ω → PosNumbers m → L S μ {(1, x)} < L S μ {(1, y)} →
  L S μ (duo ω x y m) ≤ L (Bool × S) (coinBeside μ) (duo ω (turn x y) (turn y x) (pull Prod.snd m))

/-- **A fair coin is better than fixing who is worse off**: the strict reading of `AxiomFairCoin`.

* `L`: the metric

The result is a proposition. -/
def AxiomFairCoinBetter (L : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S) (ω : ℝ)
  (x y : S → ℝ) (m : Population (S → ℝ)), μ.Ok → 0 < ω → PosNumbers m →
  L S μ {(1, x)} < L S μ {(1, y)} →
  L S μ (duo ω x y m) < L (Bool × S) (coinBeside μ) (duo ω (turn x y) (turn y x) (pull Prod.snd m))

/-- the two groups after the coin has fallen.

* `S`: the situations (implicit)
* `ω`: a number
* `x`, `y`: a number for each situation
* `m`: a population: numbers of humans with their lives
* `b`: how it fell; `ω`, `x`, `y`, `m`: as in `duo`

The result: the first group has `x` after heads and `y` after tails, the second the other life. -/
theorem pull_duo (b : Bool) (ω : ℝ) (x y : S → ℝ) (m : Population (S → ℝ)) :
    pull (Prod.mk b) (duo ω (turn x y) (turn y x) (pull Prod.snd m)) = duo ω x y m := by
  have e : pull (Prod.mk b) (pull Prod.snd m) = m := by
    rw [pull, pull, Multiset.map_map]
    exact Multiset.map_id' m
  rw [pull] at e
  rw [duo, pull, Multiset.map_cons, Multiset.map_cons, e]
  cases b
  · exact Multiset.cons_swap _ _ _
  · rfl

/-- a prospect with a coin is a prospect.

* `S`: the situations (implicit)
* `hμ`: `μ.Ok`
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times

The result is `Prospect.Ok`. -/
theorem ok_toss {μ : Prospect S} (hμ : μ.Ok) : (coinBeside μ).Ok :=
  ok_mix (ok_relabel _ hμ) (ok_relabel _ hμ) (by norm_num) (by norm_num)

/-- a population of two groups and others.

* `S`: the situations (implicit)
* `hω`, `hm`: `0 < ω`; `Lives.PosNumbers m`
* `ω`: the number of humans (implicit), `hω`: positive
* `x`, `y`: the lives
* `m`: the others (implicit), `hm`: positive numbers

The result is `Peopled`. -/
theorem duo_peopled {ω : ℝ} (hω : 0 < ω) (x y : S → ℝ) {m : Population (S → ℝ)}
    (hm : PosNumbers m) : Peopled (duo ω x y m) :=
  ⟨Multiset.cons_ne_zero, posNumbers_cons.2 ⟨hω, posNumbers_cons.2 ⟨hω, hm⟩⟩⟩

/-- the positive numbers stay when lives are read on other situations.

* `S`, `T`: the situations, the situations that are read (implicit)
* `hm`: `Lives.PosNumbers m`
* `f`: the function
* `m`: the population (implicit), `hm`: positive numbers

The result is `PosNumbers`. -/
theorem pull_pos (f : S → T) {m : Population (T → ℝ)} (hm : PosNumbers m) :
    PosNumbers (pull f m) := fun q hq => by
  obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
  exact hm q' hq'

/-- **Whoever ignores a common part of two lotteries finds the coin exactly as good as fixing who**,
whatever the metric is.

* `S`: the situations (implicit)
* `L`: the metric (implicit)
* `m`: a population: numbers of humans with their lives (implicit)
* `hs`, `hμ`, `hm`: `Pool.ReadsStreams L`; `μ.Ok`; `Lives.PosNumbers m`
* `hL`: `AxiomMixing`; `hs`: the situations count only through the lives
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `ω`, `hω`: the number of humans of each group, positive
* `x`, `y`: the lives; `m`, `hm`: the others, with positive numbers

The result is the equality of the two values. -/
theorem mixing_toss (hL : AxiomMixing L) (hs : ReadsStreams L) {μ : Prospect S} (hμ : μ.Ok)
    {ω : ℝ} (hω : 0 < ω) (x y : S → ℝ) {m : Population (S → ℝ)} (hm : PosNumbers m) :
    L (Bool × S) (coinBeside μ) (duo ω (turn x y) (turn y x) (pull Prod.snd m)) =
      L S μ (duo ω x y m) := by
  have e : ∀ b, L (Bool × S) (relabel (Prod.mk b) μ)
      (duo ω (turn x y) (turn y x) (pull Prod.snd m)) = L S μ (duo ω x y m) := fun b => by
    rw [hs, pull_duo]
  have k := fun b b' => hL (Bool × S) (duo ω (turn x y) (turn y x) (pull Prod.snd m))
    (relabel (Prod.mk b) μ) (relabel (Prod.mk b') μ) (relabel (Prod.mk false) μ) (1 / 2)
    (duo_peopled hω _ _ (pull_pos _ hm)) (ok_relabel _ hμ) (ok_relabel _ hμ) (ok_relabel _ hμ)
    (by norm_num) (by norm_num)
  simp only [e, le_refl, iff_true] at k
  rw [← e false, ← mix_self (1 / 2) (relabel (Prod.mk false) μ)]
  exact le_antisymm (k false true) (k true false)

/-- **Dominance outcome by outcome has the same consequence**, whatever the metric is.

* `S`: the situations (implicit)
* `L`: the metric (implicit)
* `μ`: an element of `Pool.Prospect S`
* `ω`: a number (implicit)
* `x`, `y`: a number for each situation
* `m`: a population: numbers of humans with their lives (implicit)
* `hs`, `hμ`, `hω`, `hm`: `Pool.ReadsStreams L`; `μ.Ok`; `0 < ω`; `Lives.PosNumbers m`
* `hL`: `AxiomStatewise`; `hs`: the situations count only through the lives
* the others: as in `mixing_toss`

The result is the equality of the two values. -/
theorem statewise_toss (hL : AxiomStatewise L) (hs : ReadsStreams L) {μ : Prospect S}
    (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω) (x y : S → ℝ) {m : Population (S → ℝ)} (hm : PosNumbers m) :
    L (Bool × S) (coinBeside μ) (duo ω (turn x y) (turn y x) (pull Prod.snd m)) =
      L S μ (duo ω x y m) := by
  classical
  have hP := duo_peopled hω (turn x y) (turn y x) (pull_pos Prod.snd hm)
  have hQ := duo_peopled hω x y hm
  let ν : Meas ℝ (Bool × Course S) :=
    mixLaw (1 / 2) (Meas.map (Prod.mk true) μ) (Meas.map (Prod.mk false) μ)
  have hν : ν.IsProb := isProb_mix (hμ.prob.map _) (hμ.prob.map _) (by norm_num) (by norm_num)
  have hO : ∀ a ∈ ν.support, a.2.Ok := fun a ha => by
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h <;>
    · obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_map (Finsupp.support_smul h)
      exact hμ.timed c hc
  have e1 : Meas.map (fun a : Bool × Course S => a.2.map (Prod.mk a.1)) ν = coinBeside μ := by
    rw [map_mix, Meas.map_map, Meas.map_map]
    rfl
  have e2 : Meas.map (fun a : Bool × Course S => a.2) ν = μ := by
    rw [map_mix, Meas.map_map, Meas.map_map]
    exact (mix_self _ _).trans Finsupp.mapDomain_id
  have k : ∀ a : Bool × Course S, L (Bool × S) (Meas.pure (a.2.map (Prod.mk a.1)))
      (duo ω (turn x y) (turn y x) (pull Prod.snd m)) = L S (Meas.pure a.2) (duo ω x y m) :=
    fun a => by
      rw [← pull_duo a.1 ω x y m, ← hs, relabel]
      exact congrArg (fun μ => L (Bool × S) μ _) Finsupp.mapDomain_single.symm
  have h1 := hL _ _ _ ν (fun a => a.2.map (Prod.mk a.1)) (fun a => a.2) _ _ hν
    (fun a ha => ⟨ok_map.2 (hO a ha), hO a ha⟩) hP hQ fun a _ => ⟨_, hQ, rfl, (k a).ge⟩
  have h2 := hL _ _ _ ν (fun a => a.2) (fun a => a.2.map (Prod.mk a.1)) _ _ hν
    (fun a ha => ⟨hO a ha, ok_map.2 (hO a ha)⟩) hQ hP fun a _ => ⟨_, hP, rfl, (k a).le⟩
  rw [e1, e2] at h1 h2
  exact le_antisymm h2 h1

/-! ### Verdicts where chance comes last -/

/-- first over the humans, then over time, then over chance: dominance outcome by outcome holds.

* `p`: the numbers, with any `ξ`, `η`, `θ`

The result is the axiom. -/
theorem htc_statewise (p : Exps) : AxiomStatewise (humansTimeChance p) :=
  (htc_last p).statewise p.θ_pos (htc_sureStreams p)

/-- first over time, then over the humans, then over chance: dominance outcome by outcome holds.

* `p`: the numbers

The result is the axiom. -/
theorem thc_statewise (p : Exps) : AxiomStatewise (timeHumansChance p) :=
  (thc_last p).statewise p.θ_pos (thc_sureStreams p)

/-- **The metric of the published note meets dominance outcome by outcome**, for all its numbers.

* `p`: the numbers

The result is the axiom. -/
theorem note_statewise (p : LongPar) : AxiomStatewise (noteLong p) := htc_statewise _

/-- first over the humans, then over time, then over chance: a common part does not matter.

* `p`: the numbers, with any `ξ`, `η`, `θ`

The result is the axiom. -/
theorem htc_mixing (p : Exps) : AxiomMixing (humansTimeChance p) := (htc_last p).mixing p.θ_pos

/-- first over time, then over the humans, then over chance: a common part does not matter.

* `p`: the numbers

The result is the axiom. -/
theorem thc_mixing (p : Exps) : AxiomMixing (timeHumansChance p) := (thc_last p).mixing p.θ_pos

/-- **The metric of the published note ignores a common part of two lotteries**, for all numbers.

* `p`: the numbers

The result is the axiom. -/
theorem note_mixing (p : LongPar) : AxiomMixing (noteLong p) := htc_mixing _

/-- whoever ignores a common part of two lotteries does not find the coin worse.

* `L`: the metric (implicit)
* `hs`: `Pool.ReadsStreams L`
* `hL`: `AxiomMixing`; `hs`: the situations count only through the lives

The result is `AxiomFairCoin L`. -/
theorem fairCoin_of_mixing (hL : AxiomMixing L) (hs : ReadsStreams L) : AxiomFairCoin L :=
  fun _ _ _ x y _ hμ hω hm _ => (mixing_toss hL hs hμ hω x y hm).ge

/-- one situation that lasts for ever, for one human.

* `S`: the situations (implicit)
* `s`: the situation
* `x`: a number for each situation
* `p`: the numbers; `s`: the situation; `x`: the life

The result is the power there, plus the constant `levelL η κ = −(1/η) log₂ κ`. -/
theorem own_stay (p : Exps) (s : S) (x : S → ℝ) :
    ownPower p (Meas.pure (.stay s)) x = x s + levelL p.η p.κ := by
  rw [ownPower, overChance_sure p.θ_pos.ne', overTime, Course.total,
    levelL_mul _ p.κ_pos (lowOf_pos _ _), levelL_lowOf p.η_pos.ne', add_comm]

/-- whoever ignores a common part of two lotteries does not find the coin better.

* `L`: the metric (implicit)
* `hs`: `Pool.ReadsStreams L`
* `p`: the numbers
* `hL`: `AxiomMixing`; `hs`: the situations count only through the lives
* `h1`: for one human the metric is the own long-term power

The result: `AxiomFairCoinBetter L` is false. -/
theorem not_fairCoinBetter_of_mixing (p : Exps) (hL : AxiomMixing L) (hs : ReadsStreams L)
    (h1 : ∀ (S : Type) (μ : Prospect S) (x : S → ℝ), L S μ {(1, x)} = ownPower p μ x) :
    ¬ AxiomFairCoinBetter L := fun h => by
  have hμ : Prospect.Ok (Meas.pure (.stay ()) : Prospect Unit) := ok_stay ()
  have h0 : PosNumbers (0 : Population (Unit → ℝ)) := fun q hq => absurd hq (Multiset.notMem_zero q)
  refine (h Unit _ 1 (fun _ => 0) (fun _ => 1) 0 hμ one_pos h0 ?_).ne'
    (mixing_toss hL hs hμ one_pos _ _ h0)
  rw [h1, h1, own_stay, own_stay]
  linarith

/-- **The metric of the published note finds a fair coin not worse than fixing who is worse off**,
for all its numbers: it finds both equal.

* `p`: the numbers

The result is the axiom. -/
theorem note_fairCoin (p : LongPar) : AxiomFairCoin (noteLong p) :=
  fairCoin_of_mixing (note_mixing p) (htc_streams _)

/-- **The strict reading fails for the metric of the published note.**

* `p`: the numbers

The result: `AxiomFairCoinBetter` is false. -/
theorem note_not_fairCoinBetter (p : LongPar) : ¬ AxiomFairCoinBetter (noteLong p) :=
  not_fairCoinBetter_of_mixing (noteExps p) (note_mixing p) (htc_streams _) fun _ => single_htc _

/-- first over time, then over the humans, then over chance: the coin is not worse.

* `p`: the numbers

The result is the axiom. -/
theorem thc_fairCoin (p : Exps) : AxiomFairCoin (timeHumansChance p) :=
  fairCoin_of_mixing (thc_mixing p) (thc_streams p)

/-- first over time, then over the humans, then over chance: the coin is not better.

* `p`: the numbers

The result: `AxiomFairCoinBetter` is false. -/
theorem thc_not_fairCoinBetter (p : Exps) : ¬ AxiomFairCoinBetter (timeHumansChance p) :=
  not_fairCoinBetter_of_mixing p (thc_mixing p) (thc_streams p) fun _ => single_thc p

/-- **First over the humans, then over time, then over chance: a fair coin is as good as fixing
who**, for all numbers.

* `p`: the numbers

The result: `AxiomFairCoin` holds, `AxiomFairCoinBetter` is false. -/
theorem htc_fairCoin (p : Exps) :
    AxiomFairCoin (humansTimeChance p) ∧ ¬ AxiomFairCoinBetter (humansTimeChance p) :=
  ⟨fairCoin_of_mixing (htc_mixing p) (htc_streams p),
    not_fairCoinBetter_of_mixing p (htc_mixing p) (htc_streams p) fun _ => single_htc p⟩

end Pool

end SafeAgents

import SafeAgents.Power.Axioms.SMPowMonoScale
import Trial.Power.Axioms.FirstIPVerdictZGadget

/-!
# Trial: First part of the proof of formula (2) for individual power on general models

Part (a): the gadget with a choice of a positive duration (profile `y`, 1, …, 1 with `k` ones) in
parallel with the gadget decided at once (profile `q`, 1, …, 1 with `m` ones) gives, by (I7-Zf)
and the product formula, `F (k m α + k f q + m f y + f (y q)) = F (k α + f y) + F (m α + f q)` with
`α = f 1`.  At `q = 0` this is `F (m X) = F X + F (m α)` for every `X ≥ α`, hence `F` is
`λ log₂ (· / α)` on `[α, ∞)` (`logOuter_of_multipliers`); at `k = m = 1` it is then
`α f (y q) = f y · f q`, hence `f` is a power (`power_of_mul`).

Part (b): the gadget in parallel with a static component with `m` goals gives the first equation;
the gadget with a wait gives, by (I6-Dr), that the order of the sums `f x + f y` is kept under every
factor `e^(−ω d₀)`, hence `f` is a power (`power_of_scale`).
-/

namespace SafeAgents

open Set

/-! ### The product of two members, and the sum over the pairs of goals -/

/-- **`coverageExactDomain` is closed under the parallel product**, for a matching whose map back is
also a right inverse, own movers matched with own movers, and event times of both components.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`, `W₂`, `H₂`, `π₂`: the two triples (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `hμ`, `hκ`: `μ` and `κ` are a matching of the movers, and `μ (κ j) = j` for every mover `j`
* `ho`: a mover is own in `H₁` exactly if its match is own in `H₂`
* `he₁`, `he₂`: the event times of the two components (`EventTimes`)
* `h₁`, `h₂`: the two triples are members of `coverageExactDomain`

The result is that the product lies in `coverageExactDomain`. -/
theorem coverageExactDomain_par {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁]
    [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ ℝ}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ ℝ) Γ₁ X₁ ℝ} {π₁ : Profile S₁ ℝ}
    {W₂ : WorldModel S₂ X₂ ℝ} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ ℝ) Γ₂ X₂ ℝ}
    {π₂ : Profile S₂ ℝ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hκ : ∀ j, μ (κ j) = j)
    (ho : ∀ i, H₂.own (μ i) = H₁.own i)
    (he₁ : W₁.toEventGameForm.EventTimes t₁ τ₁) (he₂ : W₂.toEventGameForm.EventTimes t₂ τ₂)
    (h₁ : coverageExactDomain W₁ H₁ π₁) (h₂ : coverageExactDomain W₂ H₂ π₂) :
    coverageExactDomain (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) := by
  refine ⟨coverageRecDomain_par hμ hκ ho he₁ he₂ h₁.1 h₂.1, fun m _ ps hps q hq => ?_⟩
  change (if _ then WaitLaw.fixed _ else NoWait.noWait : WaitLaw ℝ).Charges ps at hps
  split_ifs at hps
  · have h : ps = [WaitPiece.fixed _] := FinDist.Charges.of_pure hps
    subst h
    rw [List.mem_singleton.1 hq]
    trivial
  · have h : ps = [] := FinDist.Charges.of_pure hps
    subst h
    exact absurd hq List.not_mem_nil

/-- The sum over the pairs of two lists is the double sum.

* `α`, `β`: the entries (implicit)
* `φ`: the summand
* `l₁`, `l₂`: the two lists

The result is `∑_{(a, b)} φ (a, b) = ∑_a ∑_b φ (a, b)`. -/
theorem sum_map_product {α β : Type} (φ : α × β → ℝ) (l₁ : List α) (l₂ : List β) :
    ((l₁.product l₂).map φ).sum = (l₁.map fun a => (l₂.map fun b => φ (a, b)).sum).sum := by
  induction l₁ with
  | nil => simp [List.product]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp [List.product, List.map_map, Function.comp_def]

namespace IPZGadget

/-! ### The two families of components -/

/-- the goals of the first family: `none`, then `some i` for `i < k`.

* `k`: the number of goals `some i`

The result is the list of the goals. -/
def goals (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some

/-- the target states of the first family: `some i` is every state, `none` is `hit`.

* `k`: the number of goals `some i` (implicit)
* The arguments are the goal and the state, by cases.

The result is whether the state lies in the goal. -/
def target {k : ℕ} : Option (Fin k) → St → Bool
  | some _, _ => true
  | none, x => decide (x = .hit)

/-- the probabilities of the first family: `q` for the aim `none`, 0 for the others.

* `k`: the number of goals `some i` (implicit)
* `q`: the probability for `none`
* The last argument is the aim, by cases.

The result is the probability of the choice `true`. -/
def probs {k : ℕ} (q : ℝ) : Option (Fin k) → ℝ
  | none => q
  | some _ => 0

/-- The goals of the first family have no repetitions.

* `k`: the number of goals `some i`

The result is `(goals k).Nodup`. -/
theorem goals_nodup (k : ℕ) : (goals k).Nodup :=
  List.nodup_cons.2 ⟨by simp, (List.nodup_finRange k).map (Option.some_injective _)⟩

/-- The sum over the goals of the first family of a function that is `c` at every `some i`.

* `k`: the number of goals `some i`
* `φ`: the summand
* `c`: its value at `some i`
* `h`: the hypothesis that `φ (some i) = c`

The result is `φ none + k c`. -/
theorem goals_sum (k : ℕ) (φ : Option (Fin k) → ℝ) (c : ℝ) (h : ∀ i, φ (some i) = c) :
    ((goals k).map φ).sum = φ none + k * c := by
  have : ((List.finRange k).map some).map φ = List.replicate k c := by
    rw [List.map_map, List.eq_replicate_iff]
    exact ⟨by simp, fun b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      exact h i⟩
  rw [goals, List.map_cons, List.sum_cons, this, List.sum_replicate, nsmul_eq_mul]

/-- The first family lies in `coverageExactDomain`: `k ≥ 1` goals with every state, one goal `hit`.

* `k`: the number of goals `some i`
* `hk`: `1 ≤ k`
* `d`: the duration of the choice (implicit)
* `hd`: `0 ≤ d`
* `q`: the probability of `hit` (implicit)
* `hq`: `q ∈ [0, 1]`

The result is the membership of the gadget with these data. -/
theorem mem_goals (k : ℕ) (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    coverageExactDomain (world 0 d) (record true (goals k) target (probs q)) prof :=
  mem (world_wf le_rfl hd) (world_exact 0 d) true _ _ _ (goals_nodup k)
    (fun a _ => by cases a <;> simp [probs, hq.1, hq.2])
    fun _ _ => ⟨some ⟨0, hk⟩, by simp [goals], rfl⟩

/-- The capabilities of the first family at `root`: 1 for `some i`, `e^(−ω d) q` for `none`.

* `k`: the number of goals `some i` (implicit)
* `d`: the duration of the choice (implicit)
* `hd`: `0 ≤ d`
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `q`: the probability of `hit`
* `a`: the goal

The result is the capability at `root`. -/
theorem cap_goals {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (dr : Discount ℝ) (ω q : ℝ) (a : Option (Fin k)) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world 0 d)
      (record true (goals k) target (probs q)) prof false a .root
      = if a = none then expFactor ω d * q else 1 := by
  cases a with
  | none =>
    refine (cap_root le_rfl hd dr ω true (goals k) target (probs q) false none (by
      simp [target])).trans ?_
    simp [target, probs]
  | some i => exact (cap_one _ _ _ _ _ _ _ _ _ rfl).trans (by simp)

/-- The static component: `m` goals, each the one state.

* `m`: the number of goals

The result is its record. -/
def stillRecord (m : ℕ) : HumanModel sig (GoalSet (Fin m) (Fin m) Unit ℝ) (Fin m) Unit ℝ :=
  record true (List.finRange m) (fun _ _ => true) fun _ => 0

/-- The static component lies in `coverageExactDomain` for `m ≥ 1`.

* `m`: the number of goals
* `hm`: `1 ≤ m`

The result is its membership. -/
theorem mem_still (m : ℕ) (hm : 1 ≤ m) : coverageExactDomain still (stillRecord m) prof :=
  mem still_wf (fun _ h => (still_not_charges h.1).elim) true _ _ _ (List.nodup_finRange m)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) fun _ _ => ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩

/-! ### The powers of the components and of the pairs under the sum form -/

section Powers

variable {dr : Discount ℝ} {ω : ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}

/-- **The power of the human at `root` of the first family**: `F (f (e^(−ω d) q) + k f 1)`.

* `dr`, `ω`: the discount of the robot and the rate of the humans (implicit)
* `I`, `f`, `F`: the individual power, the inner and the outer function (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `k`: the number of goals `some i`
* `hk`: `1 ≤ k`
* `d`: the duration of the choice (implicit)
* `hd`: `0 ≤ d`
* `q`: the probability of `hit` (implicit)
* `hq`: `q ∈ [0, 1]`

The result is that value. -/
theorem power_goals (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (k : ℕ) (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    I.val (world 0 d) (record true (goals k) target (probs q)) prof false .root
      = F (f (expFactor ω d * q) + k * f 1) := by
  rw [hsum (world 0 d) (record true (goals k) target (probs q)) prof false .root (goals k)
    (mem_goals k hk hd hq) (goals_nodup k) fun _ => Iff.rfl]
  congr 1
  refine (goals_sum k _ (f 1) fun i => ?_).trans ?_
  · exact congrArg f ((cap_goals hd dr ω q (some i)).trans (by simp))
  · congr 1
    exact congrArg f ((cap_goals hd dr ω q none).trans (by simp))

/-- **The power of the human in the static component**: `F (m f 1)`.

* `dr`, `ω`, `I`, `f`, `F`: as in `power_goals` (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `m`: the number of goals
* `hm`: `1 ≤ m`

The result is that value. -/
theorem power_still (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (m : ℕ) (hm : 1 ≤ m) :
    I.val still (stillRecord m) prof false () = F (m * f 1) := by
  rw [hsum still (stillRecord m) prof false () (List.finRange m) (mem_still m hm)
    (List.nodup_finRange m) fun _ => Iff.rfl]
  congr 1
  refine (congrArg List.sum (List.map_congr_left (g := fun _ => f 1) fun i _ =>
    congrArg f (cap_one _ still true _ _ _ false i () rfl))).trans ?_
  simp

/-- The moves of the gadget and of the static model are represented faithfully, whatever the data
of the records.

* `X₁`, `X₂`, `Γ₁`, `Γ₂`: the states and the goal labels of the two components (implicit)
* `W₁`, `W₂`: the two world models, whose moves are all waypoint moves
* `h₁`, `h₂`: the hypotheses that every flag is `true`
* `H₁`, `H₂`: the records (implicit)
* `ho₁`, `ho₂`: no mover is own in them

The result is `ParFaithful` for the matching `id`. -/
theorem faithful {X₁ X₂ Γ₁ Γ₂ : Type} (W₁ : WorldModel sig X₁ ℝ) (W₂ : WorldModel sig X₂ ℝ)
    (h₁ : ∀ e y, W₁.wp e y = true) (h₂ : ∀ e y, W₂.wp e y = true)
    {H₁ : HumanModel sig (GoalSet Γ₁ Γ₁ X₁ ℝ) Γ₁ X₁ ℝ}
    {H₂ : HumanModel sig (GoalSet Γ₂ Γ₂ X₂ ℝ) Γ₂ X₂ ℝ} (ho₁ : ∀ i, H₁.own i = false)
    (ho₂ : ∀ i, H₂.own i = false) : ParFaithful W₁ H₁ W₂ H₂ id where
  own := fun i => (ho₂ i).trans (ho₁ i).symm
  sub₁ := fun m _ h => absurd ((h₁ _ _).symm.trans h) (by simp)
  sub₂ := fun m _ h => absurd ((h₂ _ _).symm.trans h) (by simp)
  ends₁ := fun _ _ _ => h₁ _ _
  ends₂ := fun _ _ _ => h₂ _ _

/-- **The equation of (I7-Zf) for the two families**: with `y = e^(−ω d) p` for a positive duration
`d` and `q` in the component decided at once,
`F ((f (y q) + m f y) + k (f q + m f 1)) = F (f y + k f 1) + F (f q + m f 1)`.

* `dr`, `ω`, `I`, `f`, `F`: as in `power_goals` (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `hZ`: (I7-Zf) for `I` on `coverageExactDomain`
* `k`, `m`: the numbers of goals `some i` of the two components
* `hk`, `hm`: they are at least 1
* `d`: the duration of the choice in the first component (implicit)
* `hd`: `0 < d`
* `p`, `q`: the probabilities of `hit` in the two components (implicit)
* `hp`, `hq`: they lie in `[0, 1]`

The result is that equation. -/
theorem eq_decided (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (hZ : AxiomI7ZGenFaithful I coverageExactDomain) (k m : ℕ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ} (hd : 0 < d) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    F ((f (expFactor ω d * p * q) + m * f (expFactor ω d * p)) + k * (f q + m * f 1))
      = F (f (expFactor ω d * p) + k * f 1) + F (f q + m * f 1) := by
  have h₁ := mem_goals k hk hd.le hp
  have h₂ := mem_goals m hm le_rfl hq
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  have hP := coverageExactDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes hd.le)
    (eventTimes le_rfl) h₁ h₂
  have hdec := decided true (goals m) target (probs q) false (by
    intro g _ hg
    cases g
    · simp [target] at hg
    · exact ⟨rfl, rfl⟩)
  have hx₁ : ∀ r, ((world 0 d).pre St.root).Charges r → time d St.root < eventTime d r.2 := by
    intro r hr
    have h : r = (false, .root) := FinDist.Charges.of_pure hr
    subst h
    exact hd
  have hfaith : ParFaithful (world 0 d) (record true (goals k) target (probs p)) (world 0 0)
      (record true (goals m) target (probs q)) id :=
    faithful _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
  have key := hZ (world 0 d) (record true (goals k) target (probs p)) prof (world 0 0)
    (record true (goals m) target (probs q)) prof id id (time d) (eventTime d) (time 0)
    (eventTime 0) false .root .root h₁ h₂ hμ (fun _ _ _ => rfl) hfaith (timeInState d)
    (timeInState 0) (eventTimes hd.le) (eventTimes le_rfl) hdec rfl hx₁
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) hP
  have e₂ := power_goals hsum m hm le_rfl hq
  rw [expFactor_zero, one_mul] at e₂
  have key' := key.trans (congrArg₂ (· + ·) (power_goals hsum k hk hd.le hp) e₂)
  have e₃ := hsum ((world 0 d).par (world 0 0) id id (time d) (eventTime d) (time 0) (eventTime 0))
    (HumanModel.par id id (record true (goals k) target (probs p))
      (record true (goals m) target (probs q))) (Profile.par sig sig id prof prof) false
    (.root, .root, .fresh) ((goals k).product (goals m)) hP
    ((goals_nodup k).product (goals_nodup m)) fun g => List.pair_mem_product.symm
  have hC : ∀ a ∈ goals k, ∀ b ∈ goals m,
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val
        ((world 0 d).par (world 0 0) id id (time d) (eventTime d) (time 0) (eventTime 0))
        (HumanModel.par id id (record true (goals k) target (probs p))
          (record true (goals m) target (probs q))) (Profile.par sig sig id prof prof) false (a, b)
        (.root, .root, .fresh)
      = (if a = none then expFactor ω d * p else 1) * (if b = none then q else 1) := by
    intro a ha b hb
    refine (paperGAC_par_decided dr ω hμ (fun _ _ _ => rfl) hfaith.own hfaith.sub₁
      hfaith.ends₂ (timeInState d) (timeInState 0) (eventTimes hd.le) (eventTimes le_rfl) h₁.1.1
      h₁.1.2 h₂.1.1 h₂.1.2 hdec rfl hx₁ (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) ha
      hb).trans ?_
    refine congrArg₂ (· * ·) (cap_goals hd.le dr ω p a) ((cap_goals le_rfl dr ω q b).trans ?_)
    rw [expFactor_zero, one_mul]
  refine Eq.trans ?_ (e₃.symm.trans key')
  refine congrArg F (Eq.trans ?_ (sum_map_product _ _ _).symm)
  have inner : ∀ a ∈ goals k, ((goals m).map fun b =>
      f ((paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val
        ((world 0 d).par (world 0 0) id id (time d) (eventTime d) (time 0) (eventTime 0))
        (HumanModel.par id id (record true (goals k) target (probs p))
          (record true (goals m) target (probs q))) (Profile.par sig sig id prof prof) false (a, b)
        (.root, .root, .fresh))).sum
      = f ((if a = none then expFactor ω d * p else 1) * q)
        + m * f (if a = none then expFactor ω d * p else 1) := by
    intro a ha
    refine (congrArg List.sum (List.map_congr_left fun b hb => congrArg f (hC a ha b hb))).trans ?_
    refine (goals_sum m _ (f (if a = none then expFactor ω d * p else 1)) fun i => ?_).trans ?_
    · simp
    · simp
  refine Eq.trans ?_ (congrArg List.sum (List.map_congr_left inner)).symm
  refine Eq.trans ?_ (goals_sum k _ (f q + m * f 1) fun i => ?_).symm
  · simp
  · simp

/-- **The equation of (I7-Sf) for the first family and the static component**: with
`y = e^(−ω d) p`, `F (m (f y + k f 1)) = F (f y + k f 1) + F (m f 1)`.

* `dr`, `ω`, `I`, `f`, `F`: as in `power_goals` (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `hS`: (I7-Sf) for `I` on `coverageExactDomain`
* `k`, `m`: the numbers of goals `some i` and of goals of the static component
* `hk`, `hm`: they are at least 1
* `d`: the duration of the choice in the first component (implicit)
* `hd`: `0 ≤ d`
* `p`: the probability of `hit` (implicit)
* `hp`: it lies in `[0, 1]`

The result is that equation. -/
theorem eq_static (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (hS : AxiomI7SGenFaithful I coverageExactDomain) (k m : ℕ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ} (hd : 0 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    F (m * (f (expFactor ω d * p) + k * f 1))
      = F (f (expFactor ω d * p) + k * f 1) + F (m * f 1) := by
  have h₁ := mem_goals k hk hd hp
  have h₂ := mem_still m hm
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  have hτ₂ : still.toEventGameForm.EventTimes (fun _ => (0 : ℝ)) (fun _ => 0) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => le_rfl⟩
  have ht₂ : still.toEventGameForm.TimeInState WaitLaw.fixed (fun _ => (0 : ℝ)) :=
    fun _ h => (still_not_charges h.1).elim
  have hP := coverageExactDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes hd) hτ₂ h₁ h₂
  have hfaith : ParFaithful (world 0 d) (record true (goals k) target (probs p)) still
      (stillRecord m) id :=
    faithful _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
  have key := hS (world 0 d) (record true (goals k) target (probs p)) prof still (stillRecord m)
    prof id id (time d) (eventTime d) (fun _ => 0) (fun _ => 0) false .root () h₁ h₂ hμ
    (fun _ _ _ => rfl) hfaith (timeInState d) ht₂ (eventTimes hd) hτ₂ (fun _ => rfl) rfl
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) hP
  have key' := key.trans (congrArg₂ (· + ·) (power_goals hsum k hk hd hp) (power_still hsum m hm))
  have e₃ := hsum ((world 0 d).par still id id (time d) (eventTime d) (fun _ => 0) (fun _ => 0))
    (HumanModel.par id id (record true (goals k) target (probs p)) (stillRecord m))
    (Profile.par sig sig id prof prof) false (.root, (), .fresh)
    ((goals k).product (List.finRange m)) hP
    ((goals_nodup k).product (List.nodup_finRange m)) fun g => List.pair_mem_product.symm
  have hC : ∀ a ∈ goals k, ∀ b ∈ List.finRange m,
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val
        ((world 0 d).par still id id (time d) (eventTime d) (fun _ => 0) (fun _ => 0))
        (HumanModel.par id id (record true (goals k) target (probs p)) (stillRecord m))
        (Profile.par sig sig id prof prof) false (a, b) (.root, (), .fresh)
      = if a = none then expFactor ω d * p else 1 := by
    intro a ha b hb
    refine (paperGAC_par_static dr ω hfaith.own hfaith.sub₁ (timeInState d) (eventTimes hd)
      h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2 rfl rfl (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) ha
      hb).trans ?_
    refine (congrArg₂ (· * ·) (cap_goals hd dr ω p a)
      (cap_one _ still true _ _ _ false b () rfl)).trans (mul_one _)
  refine Eq.trans ?_ (e₃.symm.trans key')
  refine congrArg F (Eq.trans ?_ (sum_map_product _ _ _).symm)
  have inner : ∀ a ∈ goals k, ((List.finRange m).map fun b =>
      f ((paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val
        ((world 0 d).par still id id (time d) (eventTime d) (fun _ => 0) (fun _ => 0))
        (HumanModel.par id id (record true (goals k) target (probs p)) (stillRecord m))
        (Profile.par sig sig id prof prof) false (a, b) (.root, (), .fresh))).sum
      = m * f (if a = none then expFactor ω d * p else 1) := by
    intro a ha
    refine (congrArg List.sum (List.map_congr_left fun b hb => congrArg f (hC a ha b hb))).trans ?_
    simp
  refine Eq.trans ?_ (congrArg List.sum (List.map_congr_left inner)).symm
  refine Eq.trans ?_ (goals_sum k _ (m * f 1) fun i => ?_).symm
  · simp only [↓reduceIte]
    ring
  · simp

end Powers

end IPZGadget

end SafeAgents

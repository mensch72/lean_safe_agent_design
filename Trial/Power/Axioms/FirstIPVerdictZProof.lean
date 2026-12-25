import SafeAgents.Power.Axioms.SMPowMonoScale
import Trial.Power.Axioms.FirstIPVerdictZGadget

/-!
# The proof of `FirstTheoremIPZFaithful`

Part (a): the gadget with a choice of a positive duration (profile `y`, 1, …, 1 with `k` ones) in
parallel with the gadget decided at once (profile `q`, 1, …, 1 with `m` ones) gives, by (I7-Zf)
and the product formula, `F (k m α + k f q + m f y + f (y q)) = F (k α + f y) + F (m α + f q)` with
`α = f 1`.  At `q = 0` this is `F (m X) = F X + F (m α)` for every `X ≥ α`, hence `F` is
`λ log₂ (· / α)` on `[α, ∞)` (`logOuter_of_multipliers`); at `k = m = 1` it is then
`α f (y q) = f y · f q`, hence `f` is a power (`power_of_mul`).

Part (b): the gadget in parallel with a static component with `m` goals gives the first equation;
the gadget with a wait gives, by (I6-D), that the order of the sums `f x + f y` is kept under every
factor `e^(−ω d₀)`, hence `f` is a power (`power_of_scale`).
-/

namespace SafeAgents

open Set

/-! ### The product of two members, and the sum over the pairs of goals -/

/-- **`coverageExactDomain` is closed under the parallel product**, for a matching whose map back is
also a right inverse, own movers matched with own movers, and event times of both components.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`; `W₂`, `H₂`, `π₂`: the two triples (implicit)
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
    fun _ => ⟨some ⟨0, hk⟩, by simp [goals], fun _ => rfl⟩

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
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) fun _ => ⟨⟨0, hm⟩, List.mem_finRange _, fun _ => rfl⟩

end IPZGadget

end SafeAgents

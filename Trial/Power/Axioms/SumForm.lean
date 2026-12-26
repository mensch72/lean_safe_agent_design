import SafeAgents.Power.Axioms.FirstIP
import Trial.Power.Axioms.PaperC

/-!
# Trial: the sum form `ldSumIP C φ` against the level I (step U6)

Step U6 of `notes/phase-a-ip-findings.md`, Section 7: the lemma (sum form) of its Section 4.1,
proved, in three parts, for every capability `C` with (C2a), (C3), (C4a) and (C5a) on the Round
domain and every inner function `φ` strictly increasing on `[0, 1]` with `φ 0 = 0`. It names
`ldSumIP`, so it stays in the trial (plan rule 37) with the paper's formulas
(`Trial/Power/Axioms/Paper.lean`), which enter the library in Phase B.

* `ldSumIP_axiomI1aI4a`, part (a): with `φ` also continuous on `[0, 1]`, `ldSumIP C φ` meets
  (I1a) to (I4a).
* `ldSumIP_axiomI5a`, part (b): with `φ` strictly convex on `[0, 1]`, it meets (I5a).
* `ldSumIP_axiomI7S`, part (c): with `φ 1 = 1`, it meets (I7-S).
* The helpers, public for steps T4, U10 and U11: the sum form `sumForm_ldSumIP`, the realised
  profiles `sumForm_ipAt` and `sumForm_mem_Icc`, the sums over nearby lists `sumForm_sum_near`,
  and the sum at a state of a static model `sumForm_sum_static`. They were the private helpers
  `convexCounterIP_sumForm`, `convexCounter_ipAt`, `convexCounter_mem_Icc`,
  `convexCounter_sum_near` and `convexCounter_sum_static` of `Trial/Power/Axioms/Counters.lean`,
  stated there for the inner function of step T4; `FindingIP4SConvexCounter` uses them and the
  parts (a) and (c).
* The EMPO paper's capability curve: `gacCurve_paperC` (`c(q) = γ_h q` for all real `γ_h` and
  `q`) and `gacGap_paperC` (`γ_C = γ_h`), for step U10.
-/

namespace SafeAgents

open Set

/-! ### The helpers -/

/-- **the sum form of `ldSumIP`**: `ldSumIP C φ` is `log₂` of the sum of `φ` over the
capabilities of the goals, on every domain.

* `C`: the capability, a Round capability object over ℝ
* `𝒟`: the domain, a class of models of the Round domain
* `φ`: the inner function

The result: `ldSumIP C φ` has the sum form for `C` on `𝒟` (`IPSumForm`), with the inner function
`φ` and the outer function `log₂`. -/
theorem sumForm_ldSumIP (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) (φ : ℝ → ℝ) :
    IPSumForm C (ldSumIP C φ) 𝒟 φ (Real.logb 2) :=
  fun _ _ _ _ _ => rfl

/-- sums of `f` over two lists that are within `δ` entry by entry, on a set where `f` moves by
less than `η` within `δ`, differ by at most `η` times the length.

* `f`: the function summed (implicit)
* `s`: the set on which the entries lie (implicit)
* `δ`: the bound on the distance of paired entries (implicit)
* `η`: the bound on the change of `f` (implicit)
* `hf`: the hypothesis that `f` moves by less than `η` between points of `s` within `δ`
* `xs`, `ys`: the two lists (implicit)
* `hn`: the hypothesis that `xs` and `ys` have the same length and paired entries within `δ`
  (`NearList`)

The result: if the entries of `xs` and of `ys` lie in `s`, then
`|∑ f(ys) − ∑ f(xs)| ≤ length xs · η`. -/
theorem sumForm_sum_near {f : ℝ → ℝ} {s : Set ℝ} {δ η : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) < η) {xs ys : List ℝ}
    (hn : NearList δ xs ys) :
    (∀ x ∈ xs, x ∈ s) → (∀ y ∈ ys, y ∈ s) →
      |(ys.map f).sum - (xs.map f).sum| ≤ xs.length * η := by
  induction hn with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro hxs hys
    have h1 := hf x (hxs x (List.mem_cons_self ..)) y (hys y (List.mem_cons_self ..))
      (by rw [Real.dist_eq]; exact hxy)
    have h2 := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      (fun z hz => hys z (List.mem_cons_of_mem _ hz))
    rw [Real.dist_eq, abs_sub_comm] at h1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |f y + (ys.map f).sum - (f x + (xs.map f).sum)|
        = |(f y - f x) + ((ys.map f).sum - (xs.map f).sum)| := by ring_nf
      _ ≤ |f y - f x| + |(ys.map f).sum - (xs.map f).sum| := abs_add_le _ _
      _ ≤ (xs.length + 1) * η := by linarith

section Helpers

variable {C : RoundGACObject ℝ} {φ : ℝ → ℝ}

/-- **the realised profiles of `ldSumIP C φ`**: their entries lie in `V₀`, the sum of `φ` over
them is at least `φ 1` (`LemmaV4`: the profile is `1 ::ₘ m′` with `m′` on `V₀ ⊆ [0, 1]`, where
`φ ≥ φ 0 = 0`), and the power is `log₂` of this sum.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `hφm`: the hypothesis that `φ` is monotone on `[0, 1]`
* `hφ0`: the hypothesis `φ 0 = 0`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: the hypothesis that `m` with the power `v` is realised by `ldSumIP C φ` on the Round
  domain (`IPAt`)

The result: the entries of `m` lie in `gacValues C`, the sum `X` of `φ` over `m` is at least
`φ 1`, and `v = log₂ X`. -/
theorem sumForm_ipAt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hφm : MonotoneOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt C (ldSumIP C φ) (roundDomain ℝ) m v) :
    (∀ x ∈ m, x ∈ gacValues C) ∧ φ 1 ≤ (m.map φ).sum ∧ v = Real.logb 2 (m.map φ).sum := by
  refine ⟨?_, ?_, IPSumForm.ipAt (@sumForm_ldSumIP C _ φ) hmv⟩ <;>
    obtain ⟨m', rfl, hV⟩ := (LemmaV4 h2 h3 h4 h5 _).2 m v hmv
  · intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact one_mem_gacValues
    · exact hV x hx
  · rw [Multiset.map_cons, Multiset.sum_cons]
    have : 0 ≤ (m'.map φ).sum := Multiset.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have hb := gacValues_bounds h3 (hV x hx)
      rw [← hφ0]
      exact hφm (left_mem_Icc.2 zero_le_one) hb hb.1
    linarith

/-- a value of `V₀` below 1 lies in `[0, γ_C]`.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `x`: the value (implicit)
* `hx`: the hypothesis `x ∈ gacValues C`
* `h1`: the hypothesis `x < 1`

The result: `x ∈ [0, gacGap C]`. -/
theorem sumForm_mem_Icc {x : ℝ} (hx : x ∈ gacValues C) (h1 : x < 1) :
    x ∈ Icc 0 (gacGap C) :=
  hx.resolve_right (ne_of_lt h1)

/-- **the sum of `φ` at a state of a static model**: it is `k φ 1`, `k` the number of the goals
that contain the state (`goalCount`); the other goals have the capability 0 ((C2a), the state
being terminal), the goals that contain it the capability 1 ((C3)).

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`: the hypotheses that `C` satisfies (C2a) and (C3) on the Round domain
* `hφ0`: the hypothesis `φ 0 = 0`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, and the goals
  (implicit)
* `M`: the Round model (implicit)
* `π`: the robot policy, a distribution over the robot's actions at each state (implicit)
* `hM`: the hypothesis that `M` with `π` lies in the Round domain (`Adm`)
* `hst`: the hypothesis that `M` is static (`IsStatic`)
* `h`: the human
* `t`: the state

The result: the sum of `φ(C^g)` over the goals `g` of `h` at `t` is `M.goalCount h t · φ 1`. -/
theorem sumForm_sum_static (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hφ0 : φ 0 = 0) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (h : Fin n)
    (t : St) :
    ((M.goals h).map fun g => φ (C.val M π h g t)).sum = M.goalCount h t * φ 1 := by
  have e : ((M.goals h).map fun g => φ (C.val M π h g t)) =
      (M.goals h).map fun g => if M.target g t then φ 1 else 0 := by
    refine List.map_congr_left fun g hg => ?_
    cases ht : M.target g t
    · rw [gac_terminal h2 hM hg (hst t) ht, hφ0]
      rfl
    · rw [gac_target h3 hM hg ht]
      rfl
  rw [e, ← Multiset.sum_coe, coe_map_ite]
  simp [RoundModel.goalCount, Multiset.sum_replicate, Multiset.sum_nsmul]

end Helpers

/-! ### The lemma (sum form) -/

section Lemma

variable {C : RoundGACObject ℝ} {φ : ℝ → ℝ}

/-- `φ 1 > 0` for `φ` strictly increasing on `[0, 1]` with `φ 0 = 0`.

* `φ`: the inner function (implicit)
* `hφm`: the hypothesis that `φ` is strictly increasing on `[0, 1]`
* `hφ0`: the hypothesis `φ 0 = 0`

The result: `0 < φ 1`. -/
private theorem sumForm_one_pos (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) : 0 < φ 1 :=
  hφ0 ▸ hφm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

/-- **The lemma (sum form), part (a)** (`notes/phase-a-ip-findings.md`, Section 4.1) [proved]:
for every capability `C` with (C2a), (C3), (C4a) and (C5a) on the Round domain and every `φ`
continuous and strictly increasing on `[0, 1]` with `φ 0 = 0`, `ldSumIP C φ`
(`I = log₂ ∑_g φ(C^g)`) meets (I1a), (I2a), (I3a) and (I4a) on the Round domain.

Every realised profile is `1 ::ₘ m′` with `m′` on `V₀ ⊆ [0, 1]` (`LemmaV4`), so its sum of `φ`
is at least `φ 1 > 0` (`sumForm_ipAt`). (I1a): the power is `log₂` of the sum over the profile.
(I2a): `log₂` is strictly increasing on `(0, ∞)`; profiles within `δ` (`NearProfile`) have sums
within `|m| η` (the uniform continuity of `φ` on `[0, 1]`, `sumForm_sum_near`), and `log₂` is
continuous at the sum. (I3a): the common entry `z` adds `φ z` to both sums. (I4a): the old goals
keep their capabilities (`GACSim.addGoal`), and the new goal adds `φ 0 = 0`.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `hφc`: the hypothesis that `φ` is continuous on `[0, 1]`
* `hφm`: the hypothesis that `φ` is strictly increasing on `[0, 1]`
* `hφ0`: the hypothesis `φ 0 = 0`

The result is the conjunction of (I1a), (I2a), (I3a) and (I4a) for `C` and `ldSumIP C φ` on the
Round domain over ℝ. -/
theorem ldSumIP_axiomI1aI4a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) :
    AxiomI1a C (ldSumIP C φ) (roundDomain ℝ) ∧ AxiomI2a C (ldSumIP C φ) (roundDomain ℝ) ∧
      AxiomI3a C (ldSumIP C φ) (roundDomain ℝ) ∧ AxiomI4a C (ldSumIP C φ) (roundDomain ℝ) := by
  have hsum := @sumForm_ldSumIP C (roundDomain ℝ) φ
  have hφ1 := sumForm_one_pos hφm hφ0
  have hreal := fun {m : Multiset ℝ} {v : ℝ} =>
    sumForm_ipAt h2 h3 h4 h5 hφm.monotoneOn hφ0 (m := m) (v := v)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  -- (I1a)
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2]
  -- (I2a), monotone part
  · intro r x y v w hv hw hxy
    obtain ⟨hV₁, hS₁, rfl⟩ := hreal hv
    obtain ⟨hV₂, -, rfl⟩ := hreal hw
    have hx := gacValues_bounds h3 (hV₁ x (Multiset.mem_cons_self _ _))
    have hy := gacValues_bounds h3 (hV₂ y (Multiset.mem_cons_self _ _))
    have := hφm hx hy hxy
    rw [Multiset.map_cons, Multiset.sum_cons] at hS₁ ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
  -- (I2a), continuous part
  · intro m v hmv ε hε
    obtain ⟨hV, hS, rfl⟩ := hreal hmv
    obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_logb (b := 2) (by linarith : (m.map φ).sum ≠ 0)) ε hε
    obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hφc)
      (η / (Multiset.card m + 1)) (div_pos hη (by positivity))
    refine ⟨δ, hδ, fun m' v' hm'v' hnear => ?_⟩
    obtain ⟨hV', -, rfl⟩ := hreal hm'v'
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := hnear
    have hb := sumForm_sum_near hφ hxy
      (fun x hx => gacValues_bounds h3 (hV x (Multiset.mem_coe.2 hx)))
      (fun y hy => gacValues_bounds h3 (hV' y (Multiset.mem_coe.2 hy)))
    simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card] at hb hlog ⊢
    have hlt : |(ys.map φ).sum - (xs.map φ).sum| < η := by
      refine hb.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    have := hlog (by rw [Real.dist_eq]; exact hlt)
    rwa [Real.dist_eq] at this
  -- (I3a)
  · intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h₁ h₂ h₁' h₂'
    obtain ⟨-, hS₁, rfl⟩ := hreal h₁
    obtain ⟨-, hS₂, rfl⟩ := hreal h₂
    obtain ⟨-, hS₁', rfl⟩ := hreal h₁'
    obtain ⟨-, hS₂', rfl⟩ := hreal h₂'
    simp only [Multiset.map_cons, Multiset.sum_cons] at hS₁ hS₂ hS₁' hS₂' ⊢
    rw [Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith),
      Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  -- (I4a)
  · intro n St Ar Ah Γ M πr h t σ s hM hD h0
    have hmem : none ∈ (M.addGoal h t σ).goals h := by simp [RoundModel.addGoal]
    have hσ : M.toRoundForm.IsJoint σ := hD.cond_joint h none hmem
    have hg : (M.addGoal h t σ).goals h = (M.goals h).map some ++ [none] := by
      simp [RoundModel.addGoal]
    rw [hsum _ _ _ _ ⟨hD, hM.2⟩, hsum _ _ _ _ hM, hg, List.map_append, List.map_map,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, hφ0, add_zero]
    congr 2
    refine List.map_congr_left fun g hg => ?_
    simp only [Function.comp_apply]
    rw [GACSim.addGoal h2 h3 h4 hM h t hσ hg s]

/-- **The lemma (sum form), part (b)** (`notes/phase-a-ip-findings.md`, Section 4.1) [proved]:
for every capability `C` with (C2a), (C3), (C4a) and (C5a) on the Round domain and every `φ`
strictly increasing and strictly convex on `[0, 1]` with `φ 0 = 0`, `ldSumIP C φ` meets (I5a)
on the Round domain.

The entries of both realised profiles lie in `V₀ ⊆ [0, 1]` (`sumForm_ipAt`), so
`0 ≤ x − δ < x < y < y + δ ≤ 1`; two adjacent chords of a strictly convex function have
increasing slopes, so the slope of `φ` over `[x − δ, x]` is below that over `[x, y]`, and this
below that over `[y, y + δ]`: `φ x + φ y < φ (x − δ) + φ (y + δ)`. The other entries add the
same to both sums, which are at least `φ 1 > 0`, and `log₂` is strictly increasing. Continuity
of `φ` is not used.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `hφm`: the hypothesis that `φ` is strictly increasing on `[0, 1]`
* `hφ0`: the hypothesis `φ 0 = 0`
* `hφv`: the hypothesis that `φ` is strictly convex on `[0, 1]`

The result is (I5a) for `C` and `ldSumIP C φ` on the Round domain over ℝ. -/
theorem ldSumIP_axiomI5a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφv : StrictConvexOn ℝ (Icc 0 1) φ) :
    AxiomI5a C (ldSumIP C φ) (roundDomain ℝ) := by
  have hφ1 := sumForm_one_pos hφm hφ0
  intro r x y δ v₁ v₂ hxy hδ h₁ h₂
  obtain ⟨hV₁, hS₁, rfl⟩ := sumForm_ipAt h2 h3 h4 h5 hφm.monotoneOn hφ0 h₁
  obtain ⟨hV₂, -, rfl⟩ := sumForm_ipAt h2 h3 h4 h5 hφm.monotoneOn hφ0 h₂
  have hx := gacValues_bounds h3 (hV₁ x (Multiset.mem_cons_self _ _))
  have hy := gacValues_bounds h3 (hV₁ y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hxd := gacValues_bounds h3 (hV₂ (x - δ) (Multiset.mem_cons_self _ _))
  have hyd := gacValues_bounds h3
    (hV₂ (y + δ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  simp only [Multiset.map_cons, Multiset.sum_cons] at hS₁ ⊢
  suffices H : φ x + φ y < φ (x - δ) + φ (y + δ) by
    exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
  have e₁ := hφv.slope_strict_mono_adjacent (x := x - δ) (y := x) (z := y) hxd hy
    (by linarith) hxy
  have e₂ := hφv.slope_strict_mono_adjacent (x := x) (y := y) (z := y + δ) hx hyd hxy
    (by linarith)
  rw [sub_sub_cancel] at e₁
  rw [add_sub_cancel_left] at e₂
  have e₃ := (e₁.trans e₂)
  rw [div_lt_div_iff_of_pos_right hδ] at e₃
  linarith

/-- **The lemma (sum form), part (c)** (`notes/phase-a-ip-findings.md`, Section 4.1) [proved]:
for every capability `C` with (C2a), (C3), (C4a) and (C5a) on the Round domain and every `φ`
strictly increasing on `[0, 1]` with `φ 0 = 0` and `φ 1 = 1`, `ldSumIP C φ` meets (I7-S) on the
Round domain.

By `LemmaV5` the profile of the product with a static component at `(s₁, t₂)` is `k` copies of
the profile at `s₁` and entries 0, `k ≥ 1` the number of the goals that contain `t₂` (coverage);
so its sum of `φ` is `k X`, `X ≥ φ 1 = 1` the sum at `s₁`. The static component's own sum is
`k φ 1 = k` (`sumForm_sum_static`), and `log₂ (k X) = log₂ X + log₂ k`. Continuity of `φ` is not
used, and of its strict monotonicity only that it is monotone.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `hφm`: the hypothesis that `φ` is strictly increasing on `[0, 1]`
* `hφ0`: the hypothesis `φ 0 = 0`
* `hφ1`: the hypothesis `φ 1 = 1`

The result is (I7-S) for `ldSumIP C φ` on the Round domain over ℝ. -/
theorem ldSumIP_axiomI7S (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    AxiomI7S (ldSumIP C φ) (roundDomain ℝ) := by
  have hsum := @sumForm_ldSumIP C (roundDomain ℝ) φ
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ h s₁ t₂ hA₁ hA₂ hst hD
  have hP : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
    ⟨hD, staticPolicy_isPolicy _ hA₁.2⟩
  have hk : 0 < M₂.goalCount h t₂ := by
    obtain ⟨g, hg, hgt⟩ := hA₂.1.coverage h t₂
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
  have hX := le_sum_capProfile h2 h3 h4 h5 hφm.monotoneOn hφ0 hA₁ h s₁
  rw [hφ1] at hX
  rw [hsum _ _ _ _ hP, hsum _ _ _ _ hA₁, hsum _ _ _ _ hA₂,
    sumForm_sum_static h2 h3 hφ0 hA₂ hst h t₂, hφ1, mul_one, sum_goals_eq_capProfile,
    sum_goals_eq_capProfile, LemmaV5 h2 h3 h4 hA₁ hA₂.1]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_replicate, Multiset.sum_replicate, hφ0, smul_zero, add_zero, nsmul_eq_mul]
  rw [Real.logb_mul (by exact_mod_cast hk.ne') (by linarith), add_comm]

end Lemma

/-! ### The EMPO paper's capability curve (for step U10) -/

/-- **the capability curve of the EMPO paper's capability is linear**: `c(q) = γ_h q`, for all
real `γ_h` and `q`. The root of R1 (`succModel q`) is not in the goal `{win}` and is followed by
`win` with the weight `q` and by `lose` with the weight `1 − q`; the trajectories `root, win` and
`root, lose` have the values `γ_h` and 0 (`limitIHit`), so `c(q) = q γ_h + (1 − q) 0`. Neither
`0 ≤ q ≤ 1` nor a range of `γ_h` is used: the computation does not need `succModel q` to lie in
the Round domain.

* `γh`: the human's discount factor
* `q`: the probability of R1

The result is `gacCurve (paperC γh) q = γh * q`. -/
theorem gacCurve_paperC (γh q : ℝ) : gacCurve (paperC γh) q = γh * q := by
  have hr : (succModel q).restLaw unitPolicy ((succModel q).cond 0 (some ())) .root =
      ((succModel q).stepLaw unitPolicy ((succModel q).cond 0 (some ())) .root).bind
        fun s' => (FinDist.pure []).map fun rest => s' :: rest := rfl
  rw [gacCurve, paperC_val, hr, FinDist.expect_bind]
  simp only [RoundForm.stepLaw, FinDist.expect_bind, FinDist.expect_map, FinDist.expect_pure,
    unitPolicy]
  simp [succModel, FinDist.expect, FinDist.pure, limitIHit_cons_false _, limitIHit_cons_true _,
    limitIHit_nil]
  ring

/-- **`γ_C` of the EMPO paper's capability is `γ_h`**: `gacGap (paperC γh) = gacCurve (paperC γh)
1 = γh` (`gacCurve_paperC`), for every real `γ_h`.

* `γh`: the human's discount factor

The result is `gacGap (paperC γh) = γh`. -/
theorem gacGap_paperC (γh : ℝ) : gacGap (paperC γh) = γh := by
  rw [gacGap, gacCurve_paperC, mul_one]

end SafeAgents

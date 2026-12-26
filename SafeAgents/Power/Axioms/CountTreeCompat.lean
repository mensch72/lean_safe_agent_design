import SafeAgents.Power.Axioms.CountTreeFirst
import SafeAgents.Power.Axioms.CountTreeGAC

/-!
# The count read from the levels C and I on 𝒟₀: compatibility with the Round forms

Step J6 of `notes/phase-a-g-semimarkov.md`, Section 6: the theorem of the note's Section 4.4 on
the domain `singletonTreeDomain`.

* **The capabilities on 𝒟₀** under the form of Proposition 1 (`GACFormWith`): they lie in
  `[0, 1]`, and in `[0, F (f 1)]` off the goal's own state (`gac_tree_mem`).
* **The sum over the goals** (`gac_goalSum`): `∑_g Ψ(C(s, g)) = Ψ(1) + ∑_c ∑_g Ψ(ψ_{q_c}(C(c, g)))`
  for every `Ψ` with `Ψ(0) = 0`, from the profile recursion (`gac_tree_self`, `gac_tree_off`,
  `gac_tree_child`); its values in two-level tree models (`twoModel_goalSum_root`).
* **The count `2^(I/λ)`** (`countOfIP`) is the sum `∑_g φ(C(s, g))` (`countOfIP_val`).
* **The converse** (`compat_of_forms`): the two identities give the local rule
  `μ(q) + (α q)^ζ (V(c) − 1)` (`compat_goalSum`), hence (CN1).
* **The direct part** (`forms_of_compat`): two leaves below one child give the additive equation
  of `φ ∘ ψ_q` in `φ` on `[0, γ_C]` (`additive_param_linear`, the additive equation on a bounded
  range in a parameter, with `gacStep_one_surj`), and Lemma M (`lemmaM`) the powers.
* `CountCompatRound` (`countCompatRound`), moved verbatim from `Trial/Power/CountTree.lean` with
  `countOfIP`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the domain 𝒟₀ of the bridge G0 (`singletonTreeDomain`). -/
local notation "𝒟₀" => singletonTreeDomain

section Steps

variable {f F : ℝ → ℝ}

/-- `ψ_q(0) = 0` (from `F (f 0) = 0`).

* `f`, `F`: the functions of the form (implicit)
* `hF0`: `F (f 0) = 0`
* `q`: the aim probability

The result is `gacStep f F q 0 = 0`. -/
theorem gacStep_zero_right (hF0 : F (f 0) = 0) (q : ℝ) : gacStep f F q 0 = 0 := by
  simp [gacStep, hF0]

/-- `ψ_0(x) = 0` (from `F (f 0) = 0`).

* `f`, `F`: the functions of the form (implicit)
* `hF0`: `F (f 0) = 0`
* `x`: the capability at the successor

The result is `gacStep f F 0 x = 0`. -/
theorem gacStep_zero_left (hF0 : F (f 0) = 0) (x : ℝ) : gacStep f F 0 x = 0 := by
  simp [gacStep, hF0]

/-- `ψ_q` maps `[0, 1]` into `[0, F (f 1)]`, for `q ∈ [0, 1]`, under the form of Proposition 1.

* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `q`, `x`: the aim probability and the capability (implicit)
* `hq`: `q ∈ [0, 1]`
* `hx`: `x ∈ [0, 1]`

The result is `gacStep f F q x ∈ [0, F (f 1)]`. -/
theorem gacStep_mem {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} (hC : GACFormWith C 𝒟 f F)
    {q x : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gacStep f F q x ∈ Set.Icc 0 (F (f 1)) := by
  obtain ⟨-, hfm, -, hFm, hF0, -, -⟩ := hC
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx0 : f 0 ≤ f x := hfm.monotoneOn h0 hx hx.1
  have hx1 : f x ≤ f 1 := hfm.monotoneOn hx h1 hx.2
  have hm : f 0 + q * (f x - f 0) ∈ Set.Icc (f 0) (f 1) := by
    refine ⟨by nlinarith [hq.1], ?_⟩
    nlinarith [hq.2, hq.1]
  have hf01 : f 0 ≤ f 1 := hx0.trans hx1
  refine ⟨?_, hFm.monotoneOn hm ⟨hf01, le_rfl⟩ hm.2⟩
  rw [← hF0]
  exact hFm.monotoneOn ⟨le_rfl, hf01⟩ hm hm.1

/-- `ψ_q` is monotone on `[0, 1]`, for `q ∈ [0, 1]`, under the form of Proposition 1.

* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `q`: the aim probability (implicit)
* `hq`: `q ∈ [0, 1]`

The result is `MonotoneOn (gacStep f F q) (Set.Icc 0 1)`. -/
theorem gacStep_mono {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} (hC : GACFormWith C 𝒟 f F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : MonotoneOn (gacStep f F q) (Set.Icc 0 1) := by
  obtain ⟨-, hfm, -, hFm, -, -, -⟩ := hC
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, f 0 + q * (f x - f 0) ∈ Set.Icc (f 0) (f 1) := by
    intro x hx
    have hx0 : f 0 ≤ f x := hfm.monotoneOn h0 hx hx.1
    have hx1 : f x ≤ f 1 := hfm.monotoneOn hx h1 hx.2
    exact ⟨by nlinarith [hq.1], by nlinarith [hq.2, hq.1]⟩
  intro x hx y hy hxy
  have := hfm.monotoneOn hx hy hxy
  exact hFm.monotoneOn (hmem x hx) (hmem y hy) (by nlinarith [hq.1])

end Steps

section Profile

variable {C : RoundGACObject ℝ} {f F : ℝ → ℝ} (hC : GACFormWith C 𝒟₀ f F)
  {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
  {h : Fin n} {g : Γ}
include hC

/-- **the capabilities on 𝒟₀ lie in `[0, 1]`, and in `[0, F (f 1)]` off the goal's state**,
under the form of Proposition 1.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `hg`: `g ∈ M.goals h`
* `s`: the state

The result is `C(s, g) ∈ [0, 1]`, and `C(s, g) ∈ [0, F (f 1)]` if `M.target g s = false`. -/
theorem gac_tree_mem (hA : Adm 𝒟₀ M πr) (hg : g ∈ M.goals h) (s : St) :
    C.val M πr h g s ∈ Set.Icc (0 : ℝ) 1 ∧
      (M.target g s = false → C.val M πr h g s ∈ Set.Icc 0 (F (f 1))) := by
  have hT : M.SingletonTree := hA.1
  have hM : M.WF := hT.1
  obtain ⟨t, ht⟩ := (hT.2.1 h).1 g hg
  have hγ : F (f 1) ≤ 1 := hC.2.2.2.2.2.1.le
  have h0γ : (0 : ℝ) ∈ Set.Icc 0 (F (f 1)) := by
    refine ⟨le_rfl, ?_⟩
    have := gacStep_mem hC (q := 0) (x := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    rw [gacStep_zero_right hC.2.2.2.2.1] at this
    exact this.2
  suffices key : ∀ k, ∀ s, M.rank s < k → C.val M πr h g s ∈ Set.Icc (0 : ℝ) 1 ∧
      (M.target g s = false → C.val M πr h g s ∈ Set.Icc 0 (F (f 1))) from
    key _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hk; omega
  | succ k ih =>
    intro s hk
    by_cases hst : s = t
    · subst hst
      have hb : M.target g s = true := (ht s).2 rfl
      rw [gac_tree_self hC hA hg ht]
      exact ⟨⟨zero_le_one, le_rfl⟩, fun hf => by rw [hb] at hf; cases hf⟩
    · have hoff : C.val M πr h g s ∈ Set.Icc 0 (F (f 1)) := by
        by_cases hr : Relation.ReflTransGen M.IsChild s t
        · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, hc, hct⟩
          · exact absurd rfl hst
          · have hlt := RoundModel.rank_lt_of_isChild hM.form hc
            rw [gac_tree_child hC (fun _ _ _ _ _ _ h => h) hA hg ht hc hct]
            exact gacStep_mem hC ⟨RoundModel.aimProb_nonneg hM hA.2 hc,
              RoundModel.aimProb_le_one hM hA.2 hc.1⟩ (ih c (by omega)).1
        · rw [gac_tree_off hC (fun _ _ _ _ _ _ h => h) hA hg ht hr]
          exact h0γ
      exact ⟨⟨hoff.1, hoff.2.trans hγ⟩, fun _ => hoff⟩

/-- **the capability at one goal, by the successors** (the profile recursion in one formula):
for `Ψ` with `Ψ(0) = 0`, `Ψ(C(s, g)) = [s ∈ g] Ψ(1) + ∑_c Ψ(ψ_{q_c}(C(c, g)))`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `hg`: `g ∈ M.goals h`
* `Ψ`: the function applied (implicit)
* `hΨ`: `Ψ 0 = 0`
* `s`: the state

The result is that equation. -/
theorem gac_goal_decomp (hA : Adm 𝒟₀ M πr) (hg : g ∈ M.goals h) {Ψ : ℝ → ℝ} (hΨ : Ψ 0 = 0)
    (s : St) :
    Ψ (C.val M πr h g s) = (if M.target g s then Ψ 1 else 0) +
      ∑ c ∈ M.children s, Ψ (gacStep f F (M.aimProb πr h s c) (C.val M πr h g c)) := by
  classical
  have hT : M.SingletonTree := hA.1
  have hM : M.WF := hT.1
  have hsub : SubDomain 𝒟₀ singletonTreeDomain := fun _ _ _ _ _ _ h => h
  obtain ⟨t, ht⟩ := (hT.2.1 h).1 g hg
  have hzero : ∀ c, ¬ Relation.ReflTransGen M.IsChild c t →
      Ψ (gacStep f F (M.aimProb πr h s c) (C.val M πr h g c)) = 0 := by
    intro c hc
    rw [gac_tree_off hC hsub hA hg ht hc, gacStep_zero_right hC.2.2.2.2.1, hΨ]
  by_cases hst : s = t
  · subst hst
    rw [gac_tree_self hC hA hg ht, ite_eq_left ((ht s).2 rfl), Finset.sum_eq_zero, add_zero]
    intro c hc
    refine hzero c fun hr => ?_
    have h₁ := RoundModel.rank_le_of_reach hM.form hr
    have h₂ := RoundModel.rank_lt_of_isChild hM.form (RoundModel.mem_children.1 hc)
    omega
  · have hb : M.target g s = false := by
      cases hb : M.target g s
      · rfl
      · exact absurd ((ht s).1 hb) hst
    rw [hb, ite_eq_right Bool.false_ne_true, zero_add]
    by_cases hr : Relation.ReflTransGen M.IsChild s t
    · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c₀, hc₀, hct⟩
      · exact absurd rfl hst
      · rw [gac_tree_child hC hsub hA hg ht hc₀ hct,
          Finset.sum_eq_single c₀ (fun c hc hne => hzero c fun hr' =>
            hne (RoundModel.child_reach_unique hM.form hT.2.2.1
              (RoundModel.mem_children.1 hc) hc₀ hr' hct))
            (fun hn => absurd (RoundModel.mem_children.2 hc₀) hn)]
    · rw [gac_tree_off hC hsub hA hg ht hr, hΨ, Finset.sum_eq_zero]
      intro c hc
      exact hzero c fun hr' => hr (hr'.head (RoundModel.mem_children.1 hc))

omit hC in
/-- the sum over the goals of an indicator of the state's own goal is its value: with singleton
goals listed once, exactly one goal is `{s}`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `a`: the value
* `s`: the state

The result is `∑_g (if M.target g s then a else 0) = a`. -/
theorem goalSum_indicator (hA : Adm 𝒟₀ M πr) (a : ℝ) (s : St) :
    ((M.goals h).map fun g => if M.target g s then a else 0).sum = a := by
  classical
  have hT : M.SingletonTree := hA.1
  obtain ⟨gs, ⟨hgs, egs⟩, ugs⟩ := (hT.2.1 h).2 s
  rw [← List.sum_toFinset _ (hT.1.goals_nodup h),
    Finset.sum_eq_single gs (fun g hg hne => ?_) (fun hn => absurd (List.mem_toFinset.2 hgs) hn),
    ite_eq_left ((egs s).2 rfl)]
  have hg' := List.mem_toFinset.1 hg
  obtain ⟨t, ht⟩ := (hT.2.1 h).1 g hg'
  cases hb : M.target g s
  · rfl
  · have hts : s = t := (ht s).1 hb
    subst hts
    exact absurd (ugs g ⟨hg', ht⟩) hne

/-- **the sum over the goals, by the successors** (the note's Section 4.4): for `Ψ` with
`Ψ(0) = 0`, `∑_g Ψ(C(s, g)) = Ψ(1) + ∑_c ∑_g Ψ(ψ_{q_c}(C(c, g)))`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `Ψ`: the function applied (implicit)
* `hΨ`: `Ψ 0 = 0`
* `s`: the state

The result is that equation. -/
theorem gac_goalSum (hA : Adm 𝒟₀ M πr) {Ψ : ℝ → ℝ} (hΨ : Ψ 0 = 0) (s : St) :
    ((M.goals h).map fun g => Ψ (C.val M πr h g s)).sum = Ψ 1 +
      ∑ c ∈ M.children s, ((M.goals h).map fun g =>
        Ψ (gacStep f F (M.aimProb πr h s c) (C.val M πr h g c))).sum := by
  classical
  have hT : M.SingletonTree := hA.1
  have hnd := hT.1.goals_nodup h
  rw [List.map_congr_left fun g hg => gac_goal_decomp hC hA hg hΨ s, List.sum_map_add,
    goalSum_indicator hA, ← List.sum_toFinset _ hnd]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => List.sum_toFinset _ hnd


/-- **the sum over the goals at a leaf of a two-level tree model**: `Ψ(1)`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `Ψ`: the function applied (implicit)
* `hΨ`: `Ψ 0 = 0`
* `i`, `j`: the leaf

The result is `∑_g Ψ(C(leaf, g)) = Ψ 1`. -/
theorem twoModel_goalSum_leaf {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Ψ 0 = 0) (i : ι) (j : κ) :
    (((twoModel ι κ q r).goals 0).map fun g =>
      Ψ (C.val (twoModel ι κ q r) unitPolicy 0 g (some (i, some j)))).sum = Ψ 1 := by
  have he : (twoModel ι κ q r).children (some (i, some j)) = ∅ := by
    rw [← Finset.val_eq_zero, twoModel_children_val, twoTree_kids_leaf]
  rw [gac_goalSum hC (twoModel_adm hq hr) hΨ, he, Finset.sum_empty, add_zero]

/-- **the sum over the goals at a child of a two-level tree model** whose leaves have siblings:
`Ψ(1) + ∑_j Ψ(ψ_{r i j}(1))`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `Ψ`: the function applied (implicit)
* `hΨ`: `Ψ 0 = 0`
* `i`: the child

The result is `∑_g Ψ(C(child, g)) = Ψ 1 + ∑ j, Ψ (gacStep f F (r i j) 1)`. -/
theorem twoModel_goalSum_child {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Ψ 0 = 0) (i : ι) :
    (((twoModel ι κ q r).goals 0).map fun g =>
      Ψ (C.val (twoModel ι κ q r) unitPolicy 0 g (some (i, none)))).sum =
        Ψ 1 + ∑ j, Ψ (gacStep f F (r i j) 1) := by
  rw [gac_goalSum hC (twoModel_adm hq hr) hΨ, Finset.sum_eq_multiset_sum, twoModel_children_val,
    twoTree_kids_child, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, twoModel_aimProb_child]
  exact twoModel_goalSum_leaf hC hq hr (Ψ := fun x => Ψ (gacStep f F (r i j) x))
    (by simp only [gacStep_zero_right hC.2.2.2.2.1, hΨ]) i j

/-- **the sum over the goals at the root of a two-level tree model** with at least two children
and at least two leaves below each: `Ψ(1) + ∑_i (Ψ(ψ_{q i}(1)) + ∑_j Ψ(ψ_{q i}(ψ_{r i j}(1))))`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`, `[Nontrivial κ]`: at least two of each
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `Ψ`: the function applied (implicit)
* `hΨ`: `Ψ 0 = 0`

The result is that equation. -/
theorem twoModel_goalSum_root {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nontrivial ι] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) {Ψ : ℝ → ℝ}
    (hΨ : Ψ 0 = 0) :
    (((twoModel ι κ q r).goals 0).map fun g =>
      Ψ (C.val (twoModel ι κ q r) unitPolicy 0 g none)).sum =
        Ψ 1 + ∑ i, (Ψ (gacStep f F (q i) 1) +
          ∑ j, Ψ (gacStep f F (q i) (gacStep f F (r i j) 1))) := by
  rw [gac_goalSum hC (twoModel_adm hq hr) hΨ, Finset.sum_eq_multiset_sum, twoModel_children_val,
    twoTree_kids_root, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, twoModel_aimProb_root]
  exact twoModel_goalSum_child hC hq hr (Ψ := fun x => Ψ (gacStep f F (q i) x))
    (by simp only [gacStep_zero_right hC.2.2.2.2.1, hΨ]) i

end Profile

/-- the count read from individual power with the scale `λ`: `V = 2^(I/λ)`.

* `I`: individual power
* `lam`: the scale `λ`

The result is the count object with the value `2 ^ (I.val M πr h s / lam)`. -/
noncomputable def countOfIP (I : RoundIPObject ℝ) (lam : ℝ) : RoundCountObject ℝ where
  val M πr h s := 2 ^ (I.val M πr h s / lam)

/-- **the count read from individual power is the sum over the goals** `∑_g φ(C(s, g))`, with the
form `I = λ ld ∑_g φ(C)` on 𝒟₀.

* `C`: the capability (implicit)
* `I`: individual power (implicit)
* `f`, `F`: the functions of the form of `C` (implicit)
* `φ`: the function of the form of `I` (implicit)
* `lam`: the scale (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `hlam`: `0 < lam`
* `hφm`: `φ` is monotone on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hIP`: `IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y)`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `h`: the human
* `s`: the state

The result is `(countOfIP I lam).val M πr h s = ∑_g φ (C.val M πr h g s)`, a sum at least 1. -/
theorem countOfIP_val {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {f F φ : ℝ → ℝ} {lam : ℝ}
    (hC : GACFormWith C 𝒟₀ f F) (hlam : 0 < lam) (hφm : MonotoneOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hIP : IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm 𝒟₀ M πr) (h : Fin n)
    (s : St) :
    (countOfIP I lam).val M πr h s = ((M.goals h).map fun g => φ (C.val M πr h g s)).sum ∧
      1 ≤ ((M.goals h).map fun g => φ (C.val M πr h g s)).sum := by
  have hM : M.WF := hA.1.1
  have h1 : 1 ≤ ((M.goals h).map fun g => φ (C.val M πr h g s)).sum := by
    rw [gac_goalSum hC hA hφ0, hφ1]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun c hc => List.sum_nonneg ?_)
    intro y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    have hcc := RoundModel.mem_children.1 hc
    have hm := gacStep_mem hC ⟨RoundModel.aimProb_nonneg (h := h) hM hA.2 hcc,
      RoundModel.aimProb_le_one (h := h) hM hA.2 hcc.1⟩ (gac_tree_mem hC hA hg c).1
    rw [← hφ0]
    exact hφm ⟨le_rfl, zero_le_one⟩ ⟨hm.1, hm.2.trans hC.2.2.2.2.2.1.le⟩ hm.1
  refine ⟨?_, h1⟩
  show (2 : ℝ) ^ (I.val M πr h s / lam) = _
  rw [hIP M πr h s hA, mul_div_cancel_left₀ _ hlam.ne']
  exact Real.rpow_logb two_pos (by norm_num) (by linarith)

/-- **every value of `[0, F (f 1)]` is `ψ_ρ(1)`** for some `ρ ∈ [0, 1]`, under the form of
Proposition 1.

* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `y`: the value
* `hy`: `y ∈ [0, F (f 1)]`

The result is `∃ ρ ∈ [0, 1], gacStep f F ρ 1 = y`. -/
theorem gacStep_one_surj {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ}
    (hC : GACFormWith C 𝒟 f F) (y : ℝ) (hy : y ∈ Set.Icc 0 (F (f 1))) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, gacStep f F ρ 1 = y := by
  obtain ⟨-, hfm, hFc, -, hF0, -, -⟩ := hC
  have h01 : f 0 < f 1 := hfm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc h01.le hFc (by rw [hF0]; exact hy)
  refine ⟨(u - f 0) / (f 1 - f 0), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
  rw [gacStep, ← hFu]
  congr 1
  have hne : f 1 - f 0 ≠ 0 := by linarith
  field_simp
  ring

/-- **the additive equation on a bounded range, in a parameter**: if `u` is continuous and
strictly increasing on `[0, γ]` with `u 0 = 0`, `A` is monotone there with `A 0 = 0`, and
`u y₁ + u y₂ = u y₃` gives `A y₁ + A y₂ = A y₃`, then `A` is proportional to `u` on `[0, γ]`.

* `y`: the value
* `u`, `A`: the two functions (implicit)
* `γ`: the end of the range (implicit)
* `hγ`: `0 < γ`
* `hu`: `u` is continuous on `[0, γ]`
* `hum`: `u` is strictly increasing on `[0, γ]`
* `hu0`: `u 0 = 0`
* `hA`: `A` is monotone on `[0, γ]`
* `hA0`: `A 0 = 0`
* `hadd`: the additive equation

The result is `A y * u γ = A γ * u y` for `y ∈ [0, γ]`. -/
theorem additive_param_linear {u A : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hu : ContinuousOn u (Set.Icc 0 γ)) (hum : StrictMonoOn u (Set.Icc 0 γ)) (hu0 : u 0 = 0)
    (hA : MonotoneOn A (Set.Icc 0 γ)) (hA0 : A 0 = 0)
    (hadd : ∀ y₁ ∈ Set.Icc 0 γ, ∀ y₂ ∈ Set.Icc 0 γ, ∀ y₃ ∈ Set.Icc 0 γ,
      u y₁ + u y₂ = u y₃ → A y₁ + A y₂ = A y₃) :
    ∀ y ∈ Set.Icc 0 γ, A y * u γ = A γ * u y := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 γ := ⟨le_rfl, hγ.le⟩
  have hγγ : γ ∈ Set.Icc 0 γ := ⟨hγ.le, le_rfl⟩
  have hU : 0 < u γ := hu0 ▸ hum h0 hγγ hγ
  have hAγ : 0 ≤ A γ := hA0 ▸ hA h0 hγγ hγ.le
  have hz : ∀ v ∈ Set.Icc 0 (u γ), ∃ z ∈ Set.Icc 0 γ, u z = v := fun v hv => by
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc hγ.le hu (by rw [hu0]; exact hv)
    exact ⟨z, hz, e⟩
  have hinj : ∀ z ∈ Set.Icc 0 γ, ∀ z' ∈ Set.Icc 0 γ, u z = u z' → z = z' :=
    fun z hz z' hz' e => hum.injOn hz hz' e
  have hle : ∀ z ∈ Set.Icc 0 γ, ∀ z' ∈ Set.Icc 0 γ, u z ≤ u z' → z ≤ z' :=
    fun z hz z' hz' e => (hum.le_iff_le hz hz').1 e
  intro y hy
  rcases hy.2.lt_or_eq with hyγ | rfl
  swap
  · ring
  have huy : u y < u γ := hum hy hγγ hyγ
  have huy0 : 0 ≤ u y := hu0 ▸ hum.monotoneOn h0 hy hy.1
  -- the bound for every `n ≥ 1`
  have hbound : ∀ N : ℕ, |A y * u γ - A γ * u y| ≤ A γ * u γ / (N + 1) := by
    intro N
    set n : ℕ := N + 1 with hn
    have hn0 : (0 : ℝ) < n := by positivity
    obtain ⟨z₁, hz₁, e₁⟩ := hz (u γ / n) ⟨by positivity, div_le_self hU.le (by
      simp [n])⟩
    -- the multiples
    have hmul : ∀ k : ℕ, k ≤ n → ∀ z ∈ Set.Icc 0 γ, u z = k * u z₁ → A z = k * A z₁ := by
      intro k
      induction k with
      | zero =>
        intro _ z hzz e
        rw [Nat.cast_zero, zero_mul, ← hu0] at e
        rw [hinj z hzz 0 h0 e, hA0]
        ring
      | succ k ih =>
        intro hk z hzz e
        have hkv : (k : ℝ) * u z₁ ∈ Set.Icc 0 (u γ) := by
          refine ⟨by rw [e₁]; positivity, ?_⟩
          rw [e₁]
          have : (k : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_succ_le hk)
          calc (k : ℝ) * (u γ / n) ≤ n * (u γ / n) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = u γ := by field_simp
        obtain ⟨z', hz', e'⟩ := hz _ hkv
        have := hadd z' hz' z₁ hz₁ z hzz (by rw [e', e]; push_cast; ring)
        rw [← this, ih (Nat.le_of_succ_le hk) z' hz' e']
        push_cast
        ring
    have hAn : A γ = n * A z₁ := hmul n le_rfl γ hγγ (by rw [e₁]; field_simp)
    -- the place of `y`
    set m : ℕ := ⌊n * u y / u γ⌋₊ with hm
    have hm1 : (m : ℝ) ≤ n * u y / u γ := Nat.floor_le (by positivity)
    have hm2 : n * u y / u γ < m + 1 := Nat.lt_floor_add_one _
    have hmn : m < n := by
      have : n * u y / u γ < n := by
        rw [div_lt_iff₀ hU]
        exact mul_lt_mul_of_pos_left huy hn0
      exact_mod_cast (Nat.floor_lt (by positivity)).2 this
    have hmv : ∀ k : ℕ, k ≤ n → (k : ℝ) * u z₁ ∈ Set.Icc 0 (u γ) := by
      intro k hk
      refine ⟨by rw [e₁]; positivity, ?_⟩
      rw [e₁]
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      calc (k : ℝ) * (u γ / n) ≤ n * (u γ / n) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = u γ := by field_simp
    obtain ⟨zm, hzm, em⟩ := hz _ (hmv m hmn.le)
    obtain ⟨zm', hzm', em'⟩ := hz _ (hmv (m + 1) hmn)
    have hlo : zm ≤ y := hle zm hzm y hy (by
      rw [em, e₁]
      have := (le_div_iff₀ hU).1 hm1
      calc (m : ℝ) * (u γ / n) = m * u γ / n := by ring
        _ ≤ n * u y / n := by gcongr
        _ = u y := by field_simp)
    have hhi : y ≤ zm' := by
      refine (hle y hy zm' hzm' ?_)
      rw [em', e₁]
      have := (div_lt_iff₀ hU).1 hm2
      have : u y ≤ ((m + 1 : ℕ) : ℝ) * u γ / n := by
        rw [le_div_iff₀ hn0]
        push_cast
        linarith
      calc u y ≤ ((m + 1 : ℕ) : ℝ) * u γ / n := this
        _ = ((m + 1 : ℕ) : ℝ) * (u γ / n) := by ring
    have hA1 := hA hzm hy hlo
    have hA2 := hA hy hzm' hhi
    rw [hmul m hmn.le zm hzm em] at hA1
    rw [hmul (m + 1) hmn zm' hzm' em'] at hA2
    have hAz : A z₁ = A γ / n := by rw [hAn]; field_simp
    rw [hAz] at hA1 hA2
    push_cast at hA2
    rw [abs_le]
    have hmu1 : (m : ℝ) * u γ ≤ n * u y := (le_div_iff₀ hU).1 hm1
    have hmu2 : n * u y < (m + 1) * u γ := (div_lt_iff₀ hU).1 hm2
    constructor
    · -- lower bound
      have : (m : ℝ) * (A γ / n) * u γ ≤ A y * u γ := mul_le_mul_of_nonneg_right hA1 hU.le
      have e2 : A γ * u y ≤ A γ * ((m + 1) * u γ / n) :=
        mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ hn0]; linarith) hAγ
      have e3 : (m : ℝ) * (A γ / n) * u γ = A γ * (m * u γ / n) := by ring
      have e4 : A γ * ((m + 1) * u γ / n) = A γ * (m * u γ / n) + A γ * u γ / n := by ring
      rw [show (N : ℝ) + 1 = n by simp [n]]
      linarith
    · have : A y * u γ ≤ ((m : ℝ) + 1) * (A γ / n) * u γ := mul_le_mul_of_nonneg_right hA2 hU.le
      have e2 : A γ * (m * u γ / n) ≤ A γ * u y :=
        mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hn0]; linarith) hAγ
      have e3 : ((m : ℝ) + 1) * (A γ / n) * u γ = A γ * (m * u γ / n) + A γ * u γ / n := by ring
      rw [show (N : ℝ) + 1 = n by simp [n]]
      linarith
  -- conclude
  by_contra hne
  have hpos : 0 < |A y * u γ - A γ * u y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (A γ * u γ / |A y * u γ - A γ * u y|)
  have := hbound N
  rw [le_div_iff₀ (by positivity)] at this
  rw [div_lt_iff₀ hpos] at hN
  nlinarith [abs_nonneg (A y * u γ - A γ * u y)]


section Compat

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {f F φ : ℝ → ℝ} {lam : ℝ}
  (hC : GACFormWith C 𝒟₀ f F) (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1))
  (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
  (hIP : IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y))

omit hlam hφc hφm hφ0 hIP in
include hC hφ1 in
/-- **the rule of the count under the two identities** (the note's Section 4.4, the converse):
if `φ = c′ (f − f 0)^ζ` on `[0, γ_C]` and `f (F (f 0 + t)) = f 0 + α t` on `[0, f γ_C − f 0]`,
then the sum over the goals at a successor is `μ(q) + (α q)^ζ (V(c) − 1)` with
`μ(q) = φ(ψ_q(1))`.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form of `C` (implicit)
* `φ`: the function of the form of `I` (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `hφ1`: `φ 1 = 1`
* `ζ`, `α`, `c'`: the constants (implicit)
* `hα`: `0 < α`
* `h₁`: the first identity
* `h₂`: the second identity
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `h`: the human
* `q`: the aim probability (implicit)
* `hq`: `q ∈ [0, 1]`
* `c`: the state

The result is `∑_g φ(ψ_q(C(c, g))) = φ(ψ_q(1)) + (α q)^ζ (∑_g φ(C(c, g)) − 1)`. -/
theorem compat_goalSum {ζ α c' : ℝ} (hα : 0 < α)
    (h₁ : ∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ)
    (h₂ : ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hA : Adm 𝒟₀ M πr) (h : Fin n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (c : St) :
    ((M.goals h).map fun g => φ (gacStep f F q (C.val M πr h g c))).sum =
      φ (gacStep f F q 1) + (α * q) ^ ζ *
        (((M.goals h).map fun g => φ (C.val M πr h g c)).sum - 1) := by
  obtain ⟨-, hfm, -, -, -, hF1, -⟩ := id hC
  have hT : M.SingletonTree := hA.1
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpsi : ∀ x ∈ Set.Icc 0 (F (f 1)), φ (gacStep f F q x) = (α * q) ^ ζ * φ x := by
    intro x hx
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hF1.le⟩
    have hγ : F (f 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hx.2, hF1.le⟩
    have hfx0 : f 0 ≤ f x := hfm.monotoneOn h0 hx1 hx.1
    have hfxγ : f x ≤ f (F (f 1)) := hfm.monotoneOn hx1 hγ hx.2
    have ht : q * (f x - f 0) ∈ Set.Icc 0 (f (F (f 1)) - f 0) :=
      ⟨mul_nonneg hq.1 (by linarith), by nlinarith [hq.1, hq.2]⟩
    have hm := gacStep_mem hC hq hx1
    rw [h₁ _ hm, h₁ x hx]
    unfold gacStep
    rw [h₂ _ ht, show f 0 + α * (q * (f x - f 0)) - f 0 = (α * q) * (f x - f 0) by ring,
      Real.mul_rpow (mul_nonneg hα.le hq.1) (by linarith)]
    ring
  have hper : ∀ g ∈ M.goals h, φ (gacStep f F q (C.val M πr h g c)) =
      (α * q) ^ ζ * φ (C.val M πr h g c) +
        (if M.target g c then φ (gacStep f F q 1) - (α * q) ^ ζ else 0) := by
    intro g hg
    cases hb : M.target g c
    · rw [hpsi _ ((gac_tree_mem hC hA hg c).2 hb)]
      simp
    · obtain ⟨t, ht⟩ := (hT.2.1 h).1 g hg
      obtain rfl := (ht c).1 hb
      rw [gac_tree_self hC hA hg ht, hφ1]
      simp
  rw [List.map_congr_left hper, List.sum_map_add, List.sum_map_mul_left, goalSum_indicator hA]
  ring

include hC hlam hφm hφ0 hφ1 hIP in
/-- **the converse of the compatibility** (the note's Section 4.4): with the two identities the
count `2^(I/λ)` has the local rule `μ(q) + (α q)^ζ (V(c) − 1)`, hence meets (CN1).

* `C`: the capability (implicit)
* `I`: individual power (implicit)
* `f`, `F`: the functions of the form of `C` (implicit)
* `φ`: the function of the form of `I` (implicit)
* `lam`: the scale (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hIP`: `IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y)`
* `ζ`, `α`, `c'`: the constants (implicit)
* `hα`: `0 < α`
* `h₁`: the first identity
* `h₂`: the second identity

The result is `AxiomCN1 (countOfIP I lam) 𝒟₀`. -/
theorem compat_of_forms {ζ α c' : ℝ} (hα : 0 < α)
    (h₁ : ∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ)
    (h₂ : ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t) :
    AxiomCN1 (countOfIP I lam) 𝒟₀ := by
  have hrule : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟₀ M πr →
      (countOfIP I lam).val M πr h s = 1 + ((childPairs (countOfIP I lam) M πr h s).map
        fun p => φ (gacStep f F p.1 1) + (α * p.1) ^ ζ * (p.2 - 1)).sum := by
    intro n St Ar Ah Γ M πr h s hA
    have hM : M.WF := hA.1.1
    have hV := fun x => countOfIP_val hC hlam hφm.monotoneOn hφ0 hφ1 hIP hA h x
    rw [(hV s).1, gac_goalSum hC hA hφ0, hφ1, childPairs, Multiset.map_map,
      Finset.sum_eq_multiset_sum]
    congr 2
    refine Multiset.map_congr rfl fun c hc => ?_
    have hcc := RoundModel.mem_children.1 hc
    simp only [Function.comp_apply]
    rw [compat_goalSum hC hφ1 hα h₁ h₂ hA h ⟨RoundModel.aimProb_nonneg hM hA.2 hcc,
      RoundModel.aimProb_le_one hM hA.2 hcc.1⟩ c, (hV c).1]
  rintro m v v' ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', rfl⟩
  rw [hrule M πr h s hA, hrule M' πr' h' s' hA', hm, hm']


include hC hlam hφc hφm hφ0 hφ1 hIP in
/-- **the compatibility forces the two identities** (the note's Section 4.4): if the count
`2^(I/λ)` meets (CN1), then `φ = c′ (f − f 0)^ζ` on `[0, γ_C]` and `f (F (f 0 + t)) = f 0 + α t`
on `[0, f γ_C − f 0]`, with `ζ > 0`, `α ∈ (0, 1)`, `c′ > 0`: two leaves below one child give the
additive equation of `φ ∘ ψ_q` in `φ` (`additive_param_linear`), and Lemma M (`lemmaM`) the
power of `H = φ ∘ F (f 0 + ·)`.

* `C`: the capability (implicit)
* `I`: individual power (implicit)
* `f`, `F`: the functions of the form of `C` (implicit)
* `φ`: the function of the form of `I` (implicit)
* `lam`: the scale (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `hlam`: `0 < lam`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hIP`: `IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y)`
* `h1`: `AxiomCN1 (countOfIP I lam) 𝒟₀`

The result is the existence of `ζ`, `α`, `c'` with the two identities. -/
theorem forms_of_compat (h1 : AxiomCN1 (countOfIP I lam) 𝒟₀) :
    ∃ ζ α c' : ℝ, 0 < ζ ∧ 0 < α ∧ α < 1 ∧ 0 < c' ∧
      (∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ) ∧
      ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t := by
  obtain ⟨hfc, hfm, hFc, hFm, hF0, hF1, -⟩ := id hC
  set γ := F (f 1) with hγdef
  set b := f γ - f 0 with hbdef
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf01 : f 0 < f 1 := hfm h0 h1' zero_lt_one
  have hγ0 : 0 < γ := by
    rw [hγdef, ← hF0]
    exact hFm ⟨le_rfl, hf01.le⟩ ⟨hf01.le, le_rfl⟩ hf01
  have hγ1 : γ < 1 := hF1
  have hγI : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0.le, hγ1.le⟩
  have hb : 0 < b := by
    rw [hbdef]
    linarith [hfm h0 hγI hγ0]
  have hfγ1 : f γ < f 1 := hfm hγI h1' hγ1
  have hsub : Set.Icc 0 γ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans hγ1.le⟩
  have hψ0 : ∀ x, gacStep f F 0 x = 0 := gacStep_zero_left hF0
  -- Step 1: the additive equation of `A_q = φ ∘ ψ_q` in `φ`
  have hadd : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc 0 γ, ∀ y₂ ∈ Set.Icc 0 γ,
      ∀ y₃ ∈ Set.Icc 0 γ, φ y₁ + φ y₂ = φ y₃ →
        φ (gacStep f F q y₁) + φ (gacStep f F q y₂) = φ (gacStep f F q y₃) := by
    intro q hq y₁ hy₁ y₂ hy₂ y₃ hy₃ e
    obtain ⟨ρ₁, hρ₁, e₁⟩ := gacStep_one_surj hC y₁ hy₁
    obtain ⟨ρ₂, hρ₂, e₂⟩ := gacStep_one_surj hC y₂ hy₂
    obtain ⟨ρ₃, hρ₃, e₃⟩ := gacStep_one_surj hC y₃ hy₃
    set qv : Bool → ℝ := fun i => if i then q else 0 with hqv
    set rA : Bool → Bool → ℝ := fun i j => if i then (if j then ρ₁ else ρ₂) else 0 with hrA
    set rB : Bool → Bool → ℝ := fun i j => if i then (if j then ρ₃ else 0) else 0 with hrB
    have hq' : ∀ i, 0 ≤ qv i ∧ qv i ≤ 1 := by
      rintro (_ | _) <;> simp [qv, hq.1, hq.2]
    have hrA' : ∀ i j, 0 ≤ rA i j ∧ rA i j ≤ 1 := by
      rintro (_ | _) (_ | _) <;> simp [rA, hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]
    have hrB' : ∀ i j, 0 ≤ rB i j ∧ rB i j ≤ 1 := by
      rintro (_ | _) (_ | _) <;> simp [rB, hρ₃.1, hρ₃.2]
    have hAA := twoModel_adm hq' hrA'
    have hAB := twoModel_adm hq' hrB'
    have hV := fun {r : Bool → Bool → ℝ} (hA : Adm 𝒟₀ (twoModel Bool Bool qv r) unitPolicy) x =>
      (countOfIP_val hC hlam hφm.monotoneOn hφ0 hφ1 hIP hA 0 x).1
    have cA : ∀ i, (countOfIP I lam).val (twoModel Bool Bool qv rA) unitPolicy 0 (some (i, none)) =
        if i then 1 + φ y₁ + φ y₂ else 1 := by
      intro i
      rw [hV hAA, twoModel_goalSum_child hC hq' hrA' hφ0, hφ1]
      rcases i with _ | _ <;> simp [rA, e₁, e₂, hψ0, hφ0, add_assoc]
    have cB : ∀ i, (countOfIP I lam).val (twoModel Bool Bool qv rB) unitPolicy 0 (some (i, none)) =
        if i then 1 + φ y₁ + φ y₂ else 1 := by
      intro i
      rw [hV hAB, twoModel_goalSum_child hC hq' hrB' hφ0, hφ1]
      rcases i with _ | _ <;> simp [rB, e₃, hψ0, hφ0, e, add_assoc]
    have hpairs : childPairs (countOfIP I lam) (twoModel Bool Bool qv rB) unitPolicy 0 none =
        childPairs (countOfIP I lam) (twoModel Bool Bool qv rA) unitPolicy 0 none := by
      rw [twoModel_childPairs_root, twoModel_childPairs_root]
      exact Multiset.map_congr rfl fun i _ => by rw [cA, cB]
    have e1 := h1 _ _ _ ⟨_, _, _, _, _, _, unitPolicy, 0, none, hAA, rfl, rfl⟩
      ⟨_, _, _, _, _, _, unitPolicy, 0, none, hAB, hpairs, rfl⟩
    rw [hV hAA, hV hAB, twoModel_goalSum_root hC hq' hrA' hφ0,
      twoModel_goalSum_root hC hq' hrB' hφ0] at e1
    simp only [Fintype.sum_bool, qv, rA, rB, ite_true, Bool.false_eq_true, ite_false, e₁, e₂,
      e₃, hψ0, hφ0, gacStep_zero_right hF0, add_zero] at e1
    linarith
  -- Step 2: `A_q` is proportional to `φ` on `[0, γ]`
  have hlin : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc 0 γ,
      φ (gacStep f F q y) * φ γ = φ (gacStep f F q γ) * φ y := by
    intro q hq
    refine additive_param_linear hγ0 (hφc.mono hsub) (hφm.mono hsub) hφ0 ?_ ?_ (hadd q hq)
    · intro x hx y hy hxy
      have hmx := gacStep_mem hC hq (hsub hx)
      have hmy := gacStep_mem hC hq (hsub hy)
      exact hφm.monotoneOn (hsub hmx) (hsub hmy) (gacStep_mono hC hq (hsub hx) (hsub hy) hxy)
    · rw [gacStep_zero_right hF0, hφ0]
  -- Step 3: `H = φ ∘ F (f 0 + ·)` and its multiplicative equation
  set H : ℝ → ℝ := fun t => φ (F (f 0 + t)) with hHdef
  have hmapF : ∀ t ∈ Set.Icc 0 b, f 0 + t ∈ Set.Icc (f 0) (f 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFγ : ∀ u ∈ Set.Icc (f 0) (f 1), F u ∈ Set.Icc 0 γ := fun u hu =>
    ⟨hF0 ▸ hFm.monotoneOn ⟨le_rfl, hf01.le⟩ hu hu.1, hFm.monotoneOn hu ⟨hf01.le, le_rfl⟩ hu.2⟩
  have hHc : ContinuousOn H (Set.Icc 0 b) := by
    refine hφc.comp (hFc.comp (continuousOn_const.add continuousOn_id) hmapF) ?_
    intro t ht
    exact hsub (hFγ _ (hmapF t ht))
  have hHm : StrictMonoOn H (Set.Icc 0 b) := by
    intro t ht t' ht' htt
    exact hφm (hsub (hFγ _ (hmapF t ht))) (hsub (hFγ _ (hmapF t' ht')))
      (hFm (hmapF t ht) (hmapF t' ht') (by linarith))
  have hH0 : H 0 = 0 := by simp [H, hF0, hφ0]
  have hAH : ∀ q y, φ (gacStep f F q y) = H (q * (f y - f 0)) := fun _ _ => rfl
  have hτ : ∀ t ∈ Set.Icc 0 b, ∃ y ∈ Set.Icc 0 γ, f y - f 0 = t := by
    intro t ht
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hγ0.le (hfc.mono hsub)
      (⟨by linarith [ht.1], by linarith [ht.2]⟩ : f 0 + t ∈ Set.Icc (f 0) (f γ))
    exact ⟨y, hy, by rw [ey]; ring⟩
  have hφγ : 0 < φ γ := hφ0 ▸ hφm h0 hγI hγ0
  have hlin1 : ∀ y ∈ Set.Icc 0 γ, H (f y - f 0) * φ γ = H b * φ y := by
    intro y hy
    have := hlin 1 h1' y hy
    rw [hAH, hAH, one_mul, one_mul] at this
    exact this
  have hmul : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 b, H (q * t) * H b = H (q * b) * H t := by
    intro q hq t ht
    obtain ⟨y, hy, ey⟩ := hτ t ht
    have eq1 := hlin q hq y hy
    rw [hAH, hAH, ey] at eq1
    have eq2 := hlin1 y hy
    rw [ey] at eq2
    refine mul_right_cancel₀ hφγ.ne' ?_
    linear_combination (H b) * eq1 - (H (q * b)) * eq2
  -- Step 4: Lemma M
  obtain ⟨ζ, hζ, hpow⟩ := lemmaM hb hHc hHm hH0 hmul
  have hHb : 0 < H b := hH0 ▸ hHm ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  set κ := H b / φ γ with hκ
  have hκ0 : 0 < κ := div_pos hHb hφγ
  -- the second identity
  have h₂ : ∀ t ∈ Set.Icc 0 b, f (F (f 0 + t)) = f 0 + κ ^ ζ⁻¹ * t := by
    intro t ht
    have hy := hFγ _ (hmapF t ht)
    have hy1 := hsub hy
    have hfy : 0 ≤ f (F (f 0 + t)) - f 0 := by linarith [hfm.monotoneOn h0 hy1 hy.1]
    have hτy : f (F (f 0 + t)) - f 0 ∈ Set.Icc 0 b :=
      ⟨hfy, by linarith [hfm.monotoneOn hy1 hγI hy.2]⟩
    have e := hlin1 _ hy
    change H (f (F (f 0 + t)) - f 0) * φ γ = H b * H t at e
    rw [hpow _ hτy, hpow t ht, Real.div_rpow hτy.1 hb.le, Real.div_rpow ht.1 hb.le] at e
    have hbz : 0 < b ^ ζ := Real.rpow_pos_of_pos hb _
    have e' : (f (F (f 0 + t)) - f 0) ^ ζ = κ * t ^ ζ := by
      rw [hκ]
      field_simp at e ⊢
      nlinarith [e, hHb, hφγ]
    have e'' : (f (F (f 0 + t)) - f 0) ^ ζ = (κ ^ ζ⁻¹ * t) ^ ζ := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hκ0 _).le ht.1, Real.rpow_inv_rpow hκ0.le hζ.ne', e']
    have := (Real.rpow_left_inj hfy (mul_nonneg (Real.rpow_pos_of_pos hκ0 _).le ht.1)
      hζ.ne').1 e''
    linarith
  -- `α < 1`
  have hα1 : κ ^ ζ⁻¹ < 1 := by
    have e := h₂ b ⟨hb.le, le_rfl⟩
    have key : f γ = f 0 + b := by rw [hbdef]; ring
    rw [← key] at e
    have hfγ0 : f 0 ≤ f γ := hfm.monotoneOn h0 hγI hγ0.le
    have hFl : F (f γ) < γ := hFm ⟨hfγ0, hfγ1.le⟩ ⟨hf01.le, le_rfl⟩ hfγ1
    have hFI : F (f γ) ∈ Set.Icc (0 : ℝ) 1 := hsub (hFγ _ ⟨hfγ0, hfγ1.le⟩)
    have hlt := hfm hFI hγI hFl
    rw [e] at hlt
    exact lt_of_mul_lt_mul_right (by linarith : κ ^ ζ⁻¹ * b < 1 * b) hb.le
  refine ⟨ζ, κ ^ ζ⁻¹, φ γ / b ^ ζ, hζ, Real.rpow_pos_of_pos hκ0 _, hα1, by positivity, ?_, h₂⟩
  -- the first identity
  intro x hx
  have hx1 := hsub hx
  have hτx : f x - f 0 ∈ Set.Icc 0 b :=
    ⟨by linarith [hfm.monotoneOn h0 hx1 hx.1], by linarith [hfm.monotoneOn hx1 hγI hx.2]⟩
  have e := hlin1 x hx
  rw [hpow _ hτx, Real.div_rpow hτx.1 hb.le] at e
  have hbz : 0 < b ^ ζ := Real.rpow_pos_of_pos hb _
  field_simp at e ⊢
  nlinarith [e]

end Compat

/-- **Theorem (compatibility with the Round forms)** (the note's Section 4.4): with `GACForm`
for `(f, F)` and `IPLogForm` for `(λ, φ)` on `singletonTreeDomain`, the count `2^(I/λ)` meets
(CN1) iff `φ = c′ (f − f 0)^ζ` on `[0, γ_C]` and `f (F (f 0 + t)) = f 0 + α t` on
`[0, f γ_C − f 0]`, for some `ζ > 0`, `α ∈ (0, 1)`, `c′ > 0`, with `γ_C = F (f 1)`.

**Status**: proved in Lean (`countCompatRound`).

The result is the proposition. -/
def CountCompatRound : Prop :=
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (f F φ : ℝ → ℝ) (lam : ℝ),
    GACFormWith C singletonTreeDomain f F → 0 < lam → ContinuousOn φ (Set.Icc 0 1) →
    StrictMonoOn φ (Set.Icc 0 1) → φ 0 = 0 → φ 1 = 1 →
    IPSumForm C I singletonTreeDomain φ (fun y => lam * Real.logb 2 y) →
    (AxiomCN1 (countOfIP I lam) singletonTreeDomain ↔
      ∃ ζ α c' : ℝ, 0 < ζ ∧ 0 < α ∧ α < 1 ∧ 0 < c' ∧
        (∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ) ∧
        ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t)

/-- `CountCompatRound` holds (`forms_of_compat`, `compat_of_forms`).

The result is `CountCompatRound`. -/
theorem countCompatRound : CountCompatRound := by
  intro C I f F φ lam hC hlam hφc hφm hφ0 hφ1 hIP
  refine ⟨forms_of_compat hC hlam hφc hφm hφ0 hφ1 hIP, ?_⟩
  rintro ⟨ζ, α, c', -, hα, -, -, h₁, h₂⟩
  exact compat_of_forms hC hlam hφm hφ0 hφ1 hIP hα h₁ h₂

end SafeAgents

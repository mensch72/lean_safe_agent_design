import SafeAgents.Power.Axioms.CountTreeModel
import SafeAgents.Power.Axioms.FirstTheorems

/-!
# The profile recursion on the domain of trees with singleton goals

Step (g) of plan task 3.8, item J3 (`notes/phase-a-g-semimarkov.md`, Section 4.2): with the form of
Proposition 1 (`GACForm`) on a subdomain of `singletonTreeDomain`, the capability of the singleton
goal `{t}` is 1 at `t`, 0 at every state from which `t` is not reached, and
`ψ_q(x) = F (f 0 + q (f x − f 0))` of its value at the successor `c` towards `t`, with `q` the aim
probability of `c` (`gacStep`). The values below 1 fill `[0, F (f 1)]` on the tree models
(`gac_tree_fill`).

* `GACFormWith`: the form of Proposition 1 with the functions `f`, `F` given; `gacForm_iff`.
* `gacStep`: the map `ψ_q`.
* `gac_tree_self`, `gac_tree_off`, `gac_tree_child`: the three cases of the profile.
* `gac_tree_fill`: every value of `[0, F (f 1)]` is the capability of a goal at depth 1 in a tree
  model of `singletonTreeDomain`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **the form of Proposition 1 with given functions**: the body of `GACForm` for the functions
`f` and `F`.

* `C`: the goal-attainment capability (level C)
* `𝒟`: the domain on which the form is claimed
* `f`: the inner function, on `[0, 1]`
* `F`: the outer function, on `[f 0, f 1]`

The result is the proposition that `C` has the form of `GACForm` on `𝒟` with `f` and `F`. -/
def GACFormWith (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) (f F : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    ContinuousOn F (Set.Icc (f 0) (f 1)) ∧ StrictMonoOn F (Set.Icc (f 0) (f 1)) ∧
    F (f 0) = 0 ∧ F (f 1) < 1 ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
      C.val M πr h g s =
        if M.target g s then 1 else if M.terminal s then 0
        else F ((M.stepLaw πr (M.cond h g) s).expect fun s' => f (C.val M πr h g s'))

/-- `GACForm` is `GACFormWith` for some functions.

* `C`: the goal-attainment capability
* `𝒟`: the domain

The result is `GACForm C 𝒟 ↔ ∃ f F, GACFormWith C 𝒟 f F`. -/
theorem gacForm_iff (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) :
    GACForm C 𝒟 ↔ ∃ f F, GACFormWith C 𝒟 f F :=
  Iff.rfl

/-- **the map `ψ_q`** of the note's Section 4.2: `ψ_q(x) = F (f 0 + q (f x − f 0))`, the
capability at a state whose successor `c` towards the goal has aim probability `q` and
capability `x`.

* `f`: the inner function
* `F`: the outer function
* `q`: the aim probability
* `x`: the capability at the successor

The result is `F (f 0 + q * (f x - f 0))`. -/
noncomputable def gacStep (f F : ℝ → ℝ) (q x : ℝ) : ℝ := F (f 0 + q * (f x - f 0))

section Profile

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- the expectation of a constant under a weighted list is its mass times the constant.

* `α`: the points (implicit)
* `d`: the weighted list
* `c`: the constant

The result is `(d.expect fun _ => c) = d.mass * c`. -/
theorem FinDist.expect_const_real {α : Type} (d : FinDist ℝ α) (c : ℝ) :
    (d.expect fun _ => c) = d.mass * c := by
  rw [FinDist.mass_eq_expect, ← FinDist.expect_mul_const]
  simp

/-- **the capability of `{t}` at `t` is 1**, with the form of Proposition 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `t`: the state of the goal (implicit)
* `hA`: `(M, πr)` is admissible in `𝒟`
* `hg`: `g` is a goal of `h`
* `ht`: `g` is the singleton `{t}`

The result is `C.val M πr h g t = 1`. -/
theorem gac_tree_self {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ}
    (hC : GACFormWith C 𝒟 f F) {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    {h : Fin n} {g : Γ} {t : St} (hA : Adm 𝒟 M πr) (hg : g ∈ M.goals h)
    (ht : M.IsSingletonOf g t) : C.val M πr h g t = 1 := by
  rw [hC.2.2.2.2.2.2 M πr h g t hA hg]
  simp [(ht t).2 rfl]

/-- **the capability of `{t}` is 0 where `t` is not reached**, with the form of Proposition 1 on
a subdomain of `singletonTreeDomain`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `h𝒟`: `𝒟` is a subdomain of `singletonTreeDomain`
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `t`: the state of the goal (implicit)
* `hA`: `(M, πr)` is admissible in `𝒟`
* `hg`: `g` is a goal of `h`
* `ht`: `g` is the singleton `{t}`
* `s`: the state (implicit)
* `hs`: `t` is not reached from `s`

The result is `C.val M πr h g s = 0`. -/
theorem gac_tree_off {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ}
    (hC : GACFormWith C 𝒟 f F) (h𝒟 : SubDomain 𝒟 singletonTreeDomain)
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {t : St}
    (hA : Adm 𝒟 M πr) (hg : g ∈ M.goals h) (ht : M.IsSingletonOf g t) {s : St}
    (hs : ¬ Relation.ReflTransGen M.IsChild s t) : C.val M πr h g s = 0 := by
  have hT : M.SingletonTree := h𝒟 M hA.1
  have hM : M.WF := hT.1
  suffices key : ∀ k, ∀ s, M.rank s < k → ¬ Relation.ReflTransGen M.IsChild s t →
      C.val M πr h g s = 0 from key _ s (Nat.lt_succ_self _) hs
  intro k
  induction k with
  | zero => intro s hk; omega
  | succ k ih =>
    intro s hk hs
    rw [hC.2.2.2.2.2.2 M πr h g s hA hg]
    have hst : M.target g s = false := by
      cases hb : M.target g s
      · rfl
      · exact absurd ((ht s).1 hb ▸ Relation.ReflTransGen.refl) hs
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · next hterm =>
      have hterm' : M.terminal s = false := by simpa using hterm
      rw [FinDist.expect_congr _ _ (fun _ => f 0), FinDist.expect_const_real,
        (RoundModel.stepLaw_isProb hM hA.2 (hM.cond_joint h g hg) hterm').2, one_mul,
        hC.2.2.2.2.1]
      intro p hp hp0
      have hc : M.IsChild s p.1 :=
        RoundModel.isChild_of_stepLaw hA.2 (hM.cond_joint h g hg) hterm' ⟨p.2, hp, hp0⟩
      have hlt := RoundModel.rank_lt_of_isChild hM.form hc
      have hnr : ¬ Relation.ReflTransGen M.IsChild p.1 t := fun hr => hs (hr.head hc)
      show f (C.val M πr h g p.1) = f 0
      rw [ih p.1 (by omega) hnr]

/-- **the capability of `{t}` above the successor `c` towards `t`** is
`ψ_q(C(c)) = F (f 0 + q (f (C(c)) − f 0))` with `q` the aim probability of `c`, with the form of
Proposition 1 on a subdomain of `singletonTreeDomain`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C 𝒟 f F`
* `h𝒟`: `𝒟` is a subdomain of `singletonTreeDomain`
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `t`: the state of the goal (implicit)
* `hA`: `(M, πr)` is admissible in `𝒟`
* `hg`: `g` is a goal of `h`
* `ht`: `g` is the singleton `{t}`
* `s`, `c`: the state and its successor (implicit)
* `hc`: `c` is a successor of `s`
* `hct`: `t` is reached from `c`

The result is `C.val M πr h g s = gacStep f F (M.aimProb πr h s c) (C.val M πr h g c)`. -/
theorem gac_tree_child {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ}
    (hC : GACFormWith C 𝒟 f F) (h𝒟 : SubDomain 𝒟 singletonTreeDomain)
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {t : St}
    (hA : Adm 𝒟 M πr) (hg : g ∈ M.goals h) (ht : M.IsSingletonOf g t) {s c : St}
    (hc : M.IsChild s c) (hct : Relation.ReflTransGen M.IsChild c t) :
    C.val M πr h g s = gacStep f F (M.aimProb πr h s c) (C.val M πr h g c) := by
  classical
  have hT : M.SingletonTree := h𝒟 M hA.1
  have hM : M.WF := hT.1
  have hlt := RoundModel.rank_lt_of_isChild hM.form hc
  have hle := RoundModel.rank_le_of_reach hM.form hct
  have hst : M.target g s = false := by
    cases hb : M.target g s
    · rfl
    · rw [(ht s).1 hb] at hlt; omega
  have hterm : M.terminal s = false := hc.1
  rw [hC.2.2.2.2.2.2 M πr h g s hA hg]
  simp only [hst, hterm, Bool.false_eq_true, ↓reduceIte]
  set d := M.stepLaw πr (M.cond h g) s
  have hJ := hM.cond_joint h g hg
  rw [FinDist.expect_congr _ _
    (fun s' => f 0 + (if s' = c then (1 : ℝ) else 0) * (f (C.val M πr h g c) - f 0))]
  · rw [FinDist.expect_add_fun, FinDist.expect_const_real, FinDist.expect_mul_const,
      ← FinDist.weight_eq_expect, ← FinDist.toFinsupp_apply,
      (RoundModel.stepLaw_isProb hM hA.2 hJ hterm).2, one_mul,
      hT.2.2.2 πr hA.2 h g hg t ht s c hc hct]
    rfl
  · intro p hp hp0
    show f (C.val M πr h g p.1) = _
    by_cases hpc : p.1 = c
    · rw [hpc]; simp
    · have hc' : M.IsChild s p.1 :=
        RoundModel.isChild_of_stepLaw hA.2 hJ hterm ⟨p.2, hp, hp0⟩
      have hnr : ¬ Relation.ReflTransGen M.IsChild p.1 t := fun hr =>
        hpc (RoundModel.child_reach_unique hM.form hT.2.2.1 hc' hc hr hct)
      rw [gac_tree_off hC h𝒟 hA hg ht hnr]
      simp [hpc]

end Profile

/-- the tree with a root `0` and two leaves `1` and `2`, on `Fin 3`.

The result is a `FinTree (Fin 3)`. -/
def cherryTree : FinTree (Fin 3) where
  all := [0, 1, 2]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 0 then none else some 0
  rank v := if v = 0 then 1 else 0
  rank_lt := by decide

/-- **the values below 1 fill `[0, F (f 1)]`**: with the form of Proposition 1 on
`singletonTreeDomain`, every `y` with `0 ≤ y ≤ F (f 1)` is the capability of the goal `{1}` at the
root of a tree model of `cherryTree`, at depth 1.

* `C`: the capability (implicit)
* `f`, `F`: the functions of the form (implicit)
* `hC`: `GACFormWith C singletonTreeDomain f F`
* `y`: the value
* `hy`: `y ∈ [0, F (f 1)]`

The result is a family `q` of aim probabilities in `[0, 1]` such that the capability of `{1}` at
the root of `cherryTree.treeModel q` under `unitPolicy` is `y`. -/
theorem gac_tree_fill {C : RoundGACObject ℝ} {f F : ℝ → ℝ}
    (hC : GACFormWith C singletonTreeDomain f F) (y : ℝ) (hy : y ∈ Set.Icc 0 (F (f 1))) :
    ∃ q : Fin 3 → ℝ, (∀ v, 0 ≤ q v ∧ q v ≤ 1) ∧
      C.val (cherryTree.treeModel q) unitPolicy 0 1 0 = y := by
  obtain ⟨-, hfm, hFc, -, hF0, -, -⟩ := id hC
  have h01 : f 0 < f 1 := hfm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc h01.le hFc (by rw [hF0]; exact hy)
  set p := (u - f 0) / (f 1 - f 0)
  have hp0 : 0 ≤ p := div_nonneg (by linarith [hu.1]) (by linarith)
  have hp1 : p ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hu.2])
  refine ⟨fun _ => p, fun _ => ⟨hp0, hp1⟩, ?_⟩
  have hq : ∀ v : Fin 3, 0 ≤ (fun _ => p) v ∧ (fun _ => p) v ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hπ : IsPolicy (cherryTree.treeModel fun _ => p).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hA : Adm singletonTreeDomain (cherryTree.treeModel fun _ => p) unitPolicy :=
    ⟨FinTree.treeModel_singletonTree hq, hπ⟩
  have hg : (1 : Fin 3) ∈ (cherryTree.treeModel fun _ => p).goals 0 := cherryTree.mem_all 1
  have ht : (cherryTree.treeModel fun _ => p).IsSingletonOf 1 1 :=
    FinTree.treeModel_isSingletonOf.2 rfl
  have hpar : cherryTree.par 1 = some 0 := rfl
  rw [gac_tree_child hC (fun _ _ _ _ _ _ h => h) hA hg ht
      (FinTree.treeModel_isChild.2 hpar) Relation.ReflTransGen.refl,
    gac_tree_self hC hA hg ht,
    FinTree.treeModel_aimProb_of_sibling hπ 0 hpar ⟨2, rfl, by decide⟩, gacStep, ← hFu]
  congr 1
  have hne : f 1 - f 0 ≠ 0 := by linarith
  simp only [p, div_mul_cancel₀ _ hne]
  ring

end SafeAgents

import SafeAgents.Power.Axioms.Realise
import SafeAgents.Power.Axioms.P
import SafeAgents.Power.Axioms.FirstTheorems

/-!
# The `n`-human profile model, and a bystander: X4

Step X4 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.1, and Section 6.2,
steps (1) and (4)): every family of individual powers in `[0, ∞)` of `n + 1` humans is realised at
one state of a model of the Round domain, where individual power has the form of `IPLogForm`
(which `FirstTheoremIPRound` gives); and a bystander, added by `addHuman`, keeps the believed
behaviour and the powers of the old humans and has the power `λ ld k` (`ld = log₂`), for every
`k ≥ 1`, as (P4a) needs.

* **The model** `profileNModel n vss qOf` (states `ProfNSt n`, branches `profileNBranches`): R3
  (`profileModel`) for `n + 1` humans. At the root the human 0 chooses a branch `(h, i)`, which
  leads to the goal state `win h i` with the probability `qOf` of the entry `i` of `vss h`; under
  the goal `(h, i)` of the human `h` the human 0 is believed to choose that branch; every human
  has the goal of all states. With `profileNModel_wf`, `profileNModel_adm`, `profileNModel_lengths`.
* **Capabilities**: `GACSim.profileNBranch` (a branch against R1, `succModel`);
  `profileNModel_goalValues` and `profileNModel_capProfile`: with `qOf = gacInv C` and the entries
  on `V₀ = [0, γ_C] ∪ {1}`, the profile of `h` at the root is `1 ::ₘ vss h`, the `n`-human form of
  the first half of `LemmaV4`.
* **Individual powers**: `profileNModel_ip` (`λ ld (1 + ∑ φ(vss h))` at the root),
  `profileNModel_ip_realised` (every family `x h ≥ 0` is realised, with `vss h` made of `j`
  entries `c ∈ [0, γ_C]`, `1 + j φ(c) = 2^(x h / λ)`), `profileN_ppAt` (every non-empty finite
  multiset of `[0, ∞)` is a realised profile, `PPAt`).
* **The bystander** `RoundModel.addBystander M a k`: `M.addHuman` with the menu `[a]` and the goal
  labels `0, …, k − 1`, each the goal of all states; the old humans act as in `M`
  (`bystanderCond`, `bystanderJoint`). `addBystander_wf` (via `addHuman_wf`, X3),
  `addBystander_keepsOld` (`KeepsOldBehaviour`), `GACSim.addBystander` and
  `addBystander_capProfile` (old capabilities kept), `addBystander_capProfile_last` (`k` times 1),
  `addBystander_ip` (old powers kept under any `IPSumForm`), `addBystander_ip_last` (`λ ld k`).
* **X4** `profileN_realised`: the realisation and the bystander together.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The sketch of the note (Section 6.1, [a sketch]) is followed.

**Choices made here.** All humans have the same menu (only the human 0's action is read), so that
every believed behaviour is a point mass on a list of menu actions. The bystander's power is
`λ ld k`, not any value: with the model fixed (as (P4a) quantifies), its believed behaviour is that
of the old humans under `M.joint`, so its capabilities take finitely many values [by hand]; the
values `λ ld k` are unbounded, which (P4a) needs. `KeepsOldBehaviour` asks the image under
`List.take n` at every state, the terminal states included, where `WF` says nothing: so
`addBystander_keepsOld` asks that the laws of `M` charge lists of length `n` only everywhere
(true of `profileNModel`).
-/

namespace SafeAgents

/-! ### The `n`-human profile model -/

/-- the states of the `n`-human profile model: the root, the terminal state outside the goals,
and a goal state `win h i` for each human `h` and each entry `i` of its list of values.

* `n`: one less than the number of humans (the humans are `Fin (n + 1)`)

The result is the type of these states; its constructors are below. -/
inductive ProfNSt (n : ℕ) : Type
  /-- the root, where the human 0 chooses a branch -/
  | root
  /-- the terminal state outside the goals -/
  | lose
  /-- the goal state of the entry `i` of the human `h`, terminal

  * `h`: the human whose goal this state is
  * `i`: the entry of the list of values of `h` -/
  | win (h : Fin (n + 1)) (i : ℕ)
  deriving DecidableEq

/-- the branches of the `n`-human profile model: the pairs `(h, i)` of a human and an entry of its
list of values, in the order of the humans.

* `n`: one less than the number of humans
* `vss`: the list of the capabilities to be realised for each human

The result is the list of the pairs `(h, i)` with `i < (vss h).length`. -/
def profileNBranches (n : ℕ) (vss : Fin (n + 1) → List ℝ) : List (Fin (n + 1) × ℕ) :=
  (List.finRange (n + 1)).flatMap fun h => (List.range (vss h).length).map fun i => (h, i)

/-- **The `n`-human profile model** (step X4 of `notes/phase-a-ptl-findings.md`, Section 7; its
Section 6.1), R3 (`profileModel`) for `n + 1` humans: one robot action; every human has the
actions `none` and `some (h, i)` for each branch; only the action of the human 0 is read. The
human `h` has the goal `none`, of all states, and the goal `some (h, i)` for each entry `i` of
`vss h`: the goal `{win h i}`, or the goal of all states if the entry is 1. Under the goal `g` the
human 0 is believed to play `g`, every other human `none`; the law that is not conditioned has
all humans play `none`. At the root the action `some (h, i)` of the human 0 leads to `win h i`
with the probability `qOf` of the entry and to `lose` otherwise; `none` leads to `lose`. The
weights of the states are 1 at `root` and `lose`.

* `n`: one less than the number of humans
* `vss`: the list of the capabilities to be realised for each human
* `qOf`: the probability chosen for each value, as in R2

The result is a model of the Round domain over ℝ with `n + 1` humans. -/
noncomputable def profileNModel (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    RoundModel (n + 1) (ProfNSt n) Unit (Option (Fin (n + 1) × ℕ)) (Option (Fin (n + 1) × ℕ))
      ℝ where
  terminal := fun
    | .root => false
    | _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => none :: (profileNBranches n vss).map some
  trans := fun x _ as =>
    match x, as with
    | .root, some (h, i) :: _ =>
      ⟨[(.win h i, (qOf ((vss h).getD i 0)).1), (.lose, 1 - (qOf ((vss h).getD i 0)).1)]⟩
    | .root, _ => FinDist.pure .lose
    | _, _ => FinDist.zero
  rank := fun
    | .root => 1
    | _ => 0
  goals := fun h => none :: (List.range (vss h).length).map fun i => some (h, i)
  target := fun g x =>
    match g with
    | none => true
    | some (h, i) => if (vss h).getD i 0 = 1 then true else decide (x = .win h i)
  cond := fun _ g _ => FinDist.pure (g :: List.replicate n none)
  joint := fun _ => FinDist.pure (List.replicate (n + 1) none)
  weight := ⟨[(.root, 1), (.lose, 1)]⟩

/-- the branches of the `n`-human profile model have no repetitions.

* `n`: one less than the number of humans
* `vss`: the list of the values of each human

The result is `(profileNBranches n vss).Nodup`. -/
theorem profileNBranches_nodup (n : ℕ) (vss : Fin (n + 1) → List ℝ) :
    (profileNBranches n vss).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun h _ => (List.nodup_range).map fun i j hij => ?_, ?_⟩
  · exact (Prod.mk.inj hij).2
  · refine (List.nodup_finRange _).pairwise_of_forall_ne fun h _ h' _ hne => ?_
    simp only [List.disjoint_left, List.mem_map, List.mem_range, not_exists, not_and]
    rintro _ ⟨i, -, rfl⟩ j - hji
    exact hne (Prod.mk.inj hji).1.symm

/-- a goal label of a human of the `n`-human profile model is an action on every menu.

* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `qOf`: the probability chosen for each value
* `h`: the human whose goal it is
* `g`: the goal label
* `hg`: `g` is a goal of `h`
* `h'`: the human whose menu is read
* `s`: the state

The result is `g ∈ (profileNModel n vss qOf).humanMenu h' s`. -/
theorem profileNModel_goal_mem_menu (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) {h : Fin (n + 1)} {g : Option (Fin (n + 1) × ℕ)}
    (hg : g ∈ (profileNModel n vss qOf).goals h) (h' : Fin (n + 1)) (s : ProfNSt n) :
    g ∈ (profileNModel n vss qOf).humanMenu h' s := by
  simp only [profileNModel, List.mem_cons, List.mem_map, List.mem_range] at hg ⊢
  rcases hg with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨(h, i), ?_, rfl⟩
    simp only [profileNBranches, List.mem_flatMap, List.mem_finRange, List.mem_map,
      List.mem_range, true_and]
    exact ⟨h, i, hi, rfl⟩

/-- **The `n`-human profile model lies in the Round domain**.

* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `qOf`: the probability chosen for each value

The result is that `profileNModel n vss qOf` satisfies the laws of the Round domain. -/
theorem profileNModel_wf (n : ℕ) (vss : Fin (n + 1) → List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    (profileNModel n vss qOf).WF := by
  have hnone : ∀ h' s, (none : Option (Fin (n + 1) × ℕ)) ∈
      (profileNModel n vss qOf).humanMenu h' s := fun _ _ => List.mem_cons_self
  -- a point mass on a list of `n + 1` actions of the menus is a joint law
  have hpure : ∀ as : List (Option (Fin (n + 1) × ℕ)), as.length = n + 1 →
      (∀ a ∈ as, ∀ h' s, a ∈ (profileNModel n vss qOf).humanMenu h' s) →
      (profileNModel n vss qOf).toRoundForm.IsJoint fun _ => FinDist.pure as := by
    intro as hl hmem s _
    refine ⟨FinDist.isProb_pure _, fun as' has' => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has'
    exact ⟨hl, hl.le, fun h' a ha => hmem a (List.mem_of_getElem? ha) h' s⟩
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, ?_⟩, ?_, ?_⟩, fun h => ?_, fun h g hg => ?_, ?_,
    fun _ _ => ⟨none, List.mem_cons_self, rfl⟩⟩
  · exact List.nodup_cons.2 ⟨by simp, (profileNBranches_nodup n vss).map (Option.some_injective _)⟩
  · rintro (_ | _ | _) hs ar _ as has
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | none :: _, _ => exact FinDist.isProb_pure _
      | some (h, i) :: _, _ =>
        exact FinDist.isProb_pair _ _ (qOf ((vss h).getD i 0)).2.1 (qOf ((vss h).getD i 0)).2.2
    all_goals simp [profileNModel] at hs
  · rintro (_ | _ | _) hs ar _ as has y hy
    · obtain ⟨hl, -⟩ := has
      match as, hl with
      | none :: _, _ =>
        obtain rfl := FinDist.Charges.of_pure hy
        simp [profileNModel]
      | some (h, i) :: _, _ =>
        obtain ⟨w, hw, -⟩ := hy
        simp only [profileNModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hw
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [profileNModel]
    all_goals simp [profileNModel] at hs
  · refine List.nodup_cons.2 ⟨by simp, ?_⟩
    exact (List.nodup_range).map fun i j hij => (Prod.mk.inj (Option.some_injective _ hij)).2
  · refine hpure _ (by simp) fun a ha h' s => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · exact profileNModel_goal_mem_menu n vss qOf hg h' s
    · rw [List.eq_of_mem_replicate ha]
      exact hnone h' s
  · refine hpure _ (by simp) fun a ha h' s => ?_
    rw [List.eq_of_mem_replicate ha]
    exact hnone h' s

/-- the `n`-human profile model with its robot's policy is an admissible pair of the Round
domain.

* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `qOf`: the probability chosen for each value

The result is `Adm (roundDomain ℝ) (profileNModel n vss qOf) unitPolicy`. -/
theorem profileNModel_adm (n : ℕ) (vss : Fin (n + 1) → List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    Adm (roundDomain ℝ) (profileNModel n vss qOf) unitPolicy :=
  ⟨profileNModel_wf n vss qOf, unitPolicy_isPolicy _ fun _ => rfl⟩

section Sim

variable {C : RoundGACObject ℝ}

/-- **`GACSim`, the `n`-human profile model against R1**: the goal `some (h, i)` of the human `h`,
for an entry `i` of `vss h` that is not 1, has at the root the capability
`gacCurve C (qOf (vss h)[i])`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `qOf`: the probability chosen for each value
* `h`: the human
* `i`: the entry (implicit)
* `hi`: `i < (vss h).length`
* `hv`: the entry is not 1

The result is the equation of the capability of `some (h, i)` at the root with
`gacCurve C (qOf ((vss h).getD i 0))`. -/
theorem GACSim.profileNBranch (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) (h : Fin (n + 1)) {i : ℕ} (hi : i < (vss h).length)
    (hv : (vss h).getD i 0 ≠ 1) :
    C.val (profileNModel n vss qOf) unitPolicy h (some (h, i)) .root =
      gacCurve C (qOf ((vss h).getD i 0)).1 := by
  let ψ : SuccSt → ProfNSt n := fun
    | .root => .root
    | .win => .win h i
    | .lose => .lose
  refine GACSim h2 h3 h4 (succModel_adm (qOf ((vss h).getD i 0)).2.1 (qOf ((vss h).getD i 0)).2.2)
    (profileNModel_adm n vss qOf) (by simp [succModel])
    (by simp only [profileNModel, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨i, hi, rfl⟩) (fun _ => True) ψ
    (fun x _ => by cases x <;> rfl)
    (fun x _ => by cases x <;> simp [profileNModel, succModel, ψ] <;> exact hv)
    (fun x _ hx _ => ?_) (fun _ _ _ _ _ _ => trivial) .root trivial
  cases x
  · rw [map_succModel_stepLaw]
    exact (RoundForm.stepLaw_pure_toFinsupp (profileNModel n vss qOf).toRoundForm ()
      ((profileNModel n vss qOf).cond h (some (h, i))) (some (h, i) :: List.replicate n none)
      .root rfl).trans (FinDist.toFinsupp_pair _ _ _ _)
  all_goals simp [succModel] at hx

/-- a list is the list of its entries read by `getD` over the range of its length.

* `l`: the list

The result is `(List.range l.length).map (fun i => l.getD i 0) = l`. -/
theorem profileN_map_getD_range (l : List ℝ) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

/-- **The capabilities at the root of the `n`-human profile model**: with `qOf = gacInv C` and
every entry in `V₀ = [0, γ_C] ∪ {1}`, the goals of the human `h` have at the root the
capabilities `1` (the goal `none`) and the entries of `vss h`, in this order.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `hvs`: every entry lies in `V₀`
* `h`: the human

The result is the equation of the list of the capabilities of the goals of `h` at the root with
`1 :: vss h`. -/
theorem profileNModel_goalValues (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (hvs : ∀ h, ∀ v ∈ vss h, v ∈ gacValues C) (h : Fin (n + 1)) :
    ((profileNModel n vss (gacInv C)).goals h).map
        (fun g => C.val (profileNModel n vss (gacInv C)) unitPolicy h g .root) = 1 :: vss h := by
  have hadm := profileNModel_adm n vss (gacInv C)
  have hone : C.val (profileNModel n vss (gacInv C)) unitPolicy h none .root = 1 :=
    gac_target h3 hadm List.mem_cons_self rfl
  have hi : ∀ i, i < (vss h).length →
      C.val (profileNModel n vss (gacInv C)) unitPolicy h (some (h, i)) .root =
        (vss h).getD i 0 := by
    intro i hi
    have hmem : (vss h).getD i 0 ∈ gacValues C := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hvs h _ (List.getElem_mem _)
    have hg : some (h, i) ∈ (profileNModel n vss (gacInv C)).goals h := by
      simp only [profileNModel, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    by_cases h1 : (vss h).getD i 0 = 1
    · rw [h1]
      exact gac_target h3 hadm hg
        (show (if (vss h).getD i 0 = 1 then true else _) = true by simp only [h1, ↓reduceIte])
    · rw [GACSim.profileNBranch h2 h3 h4 n vss _ h hi h1]
      exact gacCurve_gacInv h2 h3 h5 (hmem.resolve_right h1)
  have hg : (profileNModel n vss (gacInv C)).goals h =
      none :: (List.range (vss h).length).map fun i => some (h, i) := rfl
  rw [hg, List.map_cons, List.map_map, hone]
  congr 1
  exact (List.map_congr_left fun i hi' => hi i (List.mem_range.1 hi')).trans
    (profileN_map_getD_range (vss h))

/-- **The `n`-human profile model realises every family of profiles `{1} + m_h` on `V₀`**: at the
root the profile of capabilities of the human `h` is `1 ::ₘ vss h`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `hvs`: every entry lies in `V₀`
* `h`: the human

The result is `capProfile C (profileNModel n vss (gacInv C)) unitPolicy h .root = 1 ::ₘ vss h`. -/
theorem profileNModel_capProfile (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (hvs : ∀ h, ∀ v ∈ vss h, v ∈ gacValues C) (h : Fin (n + 1)) :
    capProfile C (profileNModel n vss (gacInv C)) unitPolicy h .root =
      1 ::ₘ (vss h : Multiset ℝ) := by
  rw [capProfile, profileNModel_goalValues h2 h3 h4 h5 n vss hvs h]
  rfl

end Sim

/-! ### Individual powers at the root -/

section IP

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **the individual power at the root of the `n`-human profile model**, where individual power
has a sum form `λ ld ∑_g φ(C^g)` with `φ 1 = 1` (as in `IPLogForm`): `λ ld (1 + ∑_v φ v)` over the
entries `v` of `vss h`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the sum form (implicit)
* `φ`: the generator of the sum form (implicit)
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `hvs`: every entry lies in `V₀`
* `h`: the human

The result is `I.val (profileNModel n vss (gacInv C)) unitPolicy h .root =
λ ld (1 + ∑_{v ∈ vss h} φ v)`. -/
theorem profileNModel_ip (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n : ℕ)
    (vss : Fin (n + 1) → List ℝ) (hvs : ∀ h, ∀ v ∈ vss h, v ∈ gacValues C) (h : Fin (n + 1)) :
    I.val (profileNModel n vss (gacInv C)) unitPolicy h .root =
      lam * Real.logb 2 (1 + ((vss h).map φ).sum) := by
  rw [hform _ _ h _ (profileNModel_adm n vss (gacInv C))]
  have e : ((profileNModel n vss (gacInv C)).goals h).map
      (fun g => φ (C.val (profileNModel n vss (gacInv C)) unitPolicy h g .root)) =
      (((profileNModel n vss (gacInv C)).goals h).map
        fun g => C.val (profileNModel n vss (gacInv C)) unitPolicy h g .root).map φ := by
    rw [List.map_map]
    rfl
  rw [e, profileNModel_goalValues h2 h3 h4 h5 n vss hvs h, List.map_cons, List.sum_cons, hφ1]

/-- the entries for one value `x ≥ 0` of individual power: `j` entries `c ∈ [0, γ_C]` with
`1 + j φ(c) = 2^(x / λ)` (the profile `{1} + j·{c}` of the note's Section 6.1).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `x`: the value (implicit)
* `hx`: `0 ≤ x`

The result is the existence of `j` and `c ∈ [0, γ_C]` with `1 + j φ(c) = 2^(x / λ)`. -/
theorem profileN_entries (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    ∃ (j : ℕ) (c : ℝ), c ∈ Set.Icc 0 (gacGap C) ∧ 1 + j * φ c = (2 : ℝ) ^ (x / lam) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (2 : ℝ) ^ (x / lam) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ Real.one_le_rpow (by norm_num) (div_nonneg hx hlam.le)
  have hg0 := gacGap_pos h2 h3 h5
  have hg1 := gacGap_lt_one h3
  have hd : 0 < φ (gacGap C) :=
    hφ0 ▸ hφm ⟨le_rfl, zero_le_one⟩ ⟨hg0.le, hg1.le⟩ hg0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈(S - 1) / φ (gacGap C)⌉₊ := ⟨_, rfl⟩
  have hceil := Nat.le_ceil ((S - 1) / φ (gacGap C))
  rw [← hj, div_le_iff₀ hd] at hceil
  have hy : (S - 1) / j ∈ Set.Icc (φ 0) (φ (gacGap C)) := by
    rw [hφ0]
    refine ⟨div_nonneg (by linarith) (Nat.cast_nonneg _), ?_⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hd.le
    · rw [div_le_iff₀ (by exact_mod_cast h0)]
      linarith
  obtain ⟨c, hc, hφc'⟩ := intermediate_value_Icc hg0.le
    (hφc.mono (Set.Icc_subset_Icc le_rfl hg1.le)) hy
  refine ⟨j, c, hc, ?_⟩
  rw [hφc', ← hS]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul] at hceil
    rw [h0, Nat.cast_zero, zero_mul]
    linarith
  · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    ring

/-- **every family of individual powers in `[0, ∞)` is realised by the `n`-human profile model**
(step X4 of `notes/phase-a-ptl-findings.md`, Section 7; its Section 6.1): where individual power
has the form of `IPLogForm`, `λ ld ∑_g φ(C^g)`, for every value `x h ≥ 0` of each of the `n + 1`
humans there are lists of capabilities on `V₀` (for `h`, `j` entries `c` with
`1 + j φ(c) = 2^(x h / λ)`) at which the root has the individual powers `x`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `xs`: the individual power to be realised for each human
* `hxs`: every `xs h` is at least 0

The result is the existence of lists `vss` on `V₀` with
`I.val (profileNModel n vss (gacInv C)) unitPolicy h .root = xs h` for every human `h`. -/
theorem profileNModel_ip_realised (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam)
    (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (n : ℕ) (xs : Fin (n + 1) → ℝ) (hxs : ∀ h, 0 ≤ xs h) :
    ∃ vss : Fin (n + 1) → List ℝ, (∀ h, ∀ v ∈ vss h, v ∈ gacValues C) ∧
      ∀ h, I.val (profileNModel n vss (gacInv C)) unitPolicy h .root = xs h := by
  choose j c hc hjc using fun h => profileN_entries h2 h3 h5 hlam hφc hφm hφ0 (hxs h)
  have hvs : ∀ h, ∀ v ∈ List.replicate (j h) (c h), v ∈ gacValues C := fun h v hv => by
    rw [List.eq_of_mem_replicate hv]
    exact Or.inl (hc h)
  refine ⟨fun h => List.replicate (j h) (c h), hvs, fun h => ?_⟩
  rw [profileNModel_ip h2 h3 h4 h5 hφ1 hform n _ hvs h, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, hjc h, Real.logb_rpow (by norm_num) (by norm_num)]
  field_simp

end IP

/-! ### A bystander with `k` goals of all states -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **the believed behaviour with a bystander** (for `addBystander`): the old humans act as in `M`
and the added human plays `a`; under a goal of an old human `h` as under `M.cond h`, and under
every other label as under `M.joint`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `M`: the model
* `a`: the action of the added human

The result is the joint law of the `n + 1` humans for each human, label and state. -/
def bystanderCond (M : RoundModel n St Ar Ah Γ K) (a : Ah) :
    Fin (n + 1) → Γ ⊕ ℕ → St → FinDist K (List Ah) := fun h g s =>
  match g with
  | .inl g =>
    if hh : h.val < n then (M.cond ⟨h.val, hh⟩ g s).map (· ++ [a])
    else (M.joint s).map (· ++ [a])
  | .inr _ => (M.joint s).map (· ++ [a])

/-- **the law that is not conditioned, with a bystander**: the old humans act as under `M.joint`
and the added human plays `a`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `bystanderCond` (implicit)
* `M`: the model
* `a`: the action of the added human

The result is the joint law of the `n + 1` humans at each state. -/
def bystanderJoint (M : RoundModel n St Ar Ah Γ K) (a : Ah) : St → FinDist K (List Ah) :=
  fun s => (M.joint s).map (· ++ [a])

/-- **A bystander with `k` goals of all states** (step X4 of `notes/phase-a-ptl-findings.md`,
Section 7; for (P4a), its Section 6.2, step (4)): `M.addHuman` with the added human's menu `[a]`,
the goal labels `0, …, k − 1`, each the goal of all states, and the believed behaviour
`bystanderCond`, `bystanderJoint`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `bystanderCond` (implicit)
* `M`: the model
* `a`: the single action of the added human
* `k`: the number of goals of the added human

The result is a model with `n + 1` humans and goal labels `Γ ⊕ ℕ`. -/
def addBystander (M : RoundModel n St Ar Ah Γ K) (a : Ah) (k : ℕ) :
    RoundModel (n + 1) St Ar Ah (Γ ⊕ ℕ) K :=
  M.addHuman (fun _ => [a]) (List.range k) (fun _ _ => true) (M.bystanderCond a)
    (M.bystanderJoint a)

/-- a joint law of `M`, with the added human playing `a`, is a joint law of `M.addHuman` with the
menu `[a]`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `bystanderCond` (implicit)
* `Γ'`: the goal labels of the added human (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model
* `a`: the action of the added human (implicit)
* `goals'`, `target'`, `cond'`, `joint'`: the other data of `addHuman` (implicit)
* `ν`: the joint law of the old humans (implicit)
* `hν`: `ν` is a joint law of `M`

The result is that `s ↦ (ν s).map (· ++ [a])` is a joint law of the new form. -/
theorem isJoint_map_append {Γ' : Type} [Semiring K] [PartialOrder K]
    (M : RoundModel n St Ar Ah Γ K) {a : Ah} {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) :
    (M.addHuman (fun _ => [a]) goals' target' cond' joint').toRoundForm.IsJoint
      fun s => (ν s).map (· ++ [a]) := by
  intro s hs
  refine ⟨(hν s hs).1.map _, fun as' has' => ?_⟩
  obtain ⟨as, has, rfl⟩ := FinDist.charges_map_iff.1 has'
  obtain ⟨hl, -, hok⟩ := (hν s hs).2 as has
  refine ⟨by simp [hl], by simp [hl], fun h b hb => ?_⟩
  by_cases hh : h.val < n
  · rw [List.getElem?_append_left (by omega)] at hb
    simpa [addHuman, hh] using hok ⟨h.val, hh⟩ b hb
  · have hn : h.val = n := by omega
    rw [List.getElem?_append_right (by omega), hn, hl, Nat.sub_self] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [addHuman, hh]

/-- **the bystander does not lead out of the Round domain**, if it has a goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `bystanderCond` (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`

The result is `(M.addBystander a k).WF`. -/
theorem addBystander_wf [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) (a : Ah) {k : ℕ} (hk : 0 < k) : (M.addBystander a k).WF := by
  refine M.addHuman_wf hM (fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩)
    List.nodup_range (fun h g hg => ?_) (isJoint_map_append M hM.joint_joint)
    fun _ => ⟨0, List.mem_range.2 hk, rfl⟩
  by_cases hh : h.val < n
  · simp only [addHuman, hh, ↓reduceDIte, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have e : M.bystanderCond a h (.inl g') = fun s => (M.cond ⟨h.val, hh⟩ g' s).map (· ++ [a]) := by
      funext s
      simp only [bystanderCond, hh, ↓reduceDIte]
    rw [e]
    exact isJoint_map_append M (hM.cond_joint _ g' hg')
  · simp only [addHuman, hh, ↓reduceDIte, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg
    exact isJoint_map_append M hM.joint_joint

/-- keeping the first `n` actions undoes the bystander's action, where the law charges lists of
length `n` only.

* `n`, `Ah`, `K`: the number of humans, the humans' actions and the scalars (implicit)
* `[Semiring K]`: the arithmetic of the denotations
* `d`: the law of the old humans' joint action (implicit)
* `a`: the action of the added human
* `hd`: `d` charges lists of length `n` only

The result is the equation of the image of `(d.map (· ++ [a]))` under `List.take n` with `d`, as
finite measures. -/
private theorem profileN_take_append [Semiring K] {d : FinDist K (List Ah)} (a : Ah)
    (hd : ∀ as, d.Charges as → as.length = n) :
    ((d.map (· ++ [a])).map (List.take n)).toFinsupp = d.toFinsupp := by
  rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, Meas.map_map]
  unfold Meas.map
  have e : Finsupp.mapDomain (List.take n ∘ fun x => x ++ [a]) d.toFinsupp =
      Finsupp.mapDomain id d.toFinsupp :=
    Finsupp.mapDomain_congr fun as has =>
      List.take_left' (hd as (FinDist.charges_of_mem_support has))
  rw [e, Finsupp.mapDomain_id]

/-- **the bystander keeps the believed behaviour of the old humans** (`KeepsOldBehaviour`, the
hypothesis of (P4a)), if every law of `M` charges joint actions of the `n` humans only, at every
state (at the terminal states too, where `WF` says nothing).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `bystanderCond` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars of the axioms
* `M`: the model
* `a`: the action of the added human
* `k`: the number of its goals
* `hlen`: at every state, `M.joint` and every `M.cond h g` (`g` a goal of `h`) charge lists of
  length `n` only

The result is `M.KeepsOldBehaviour (List.range k) (M.bystanderCond a) (M.bystanderJoint a)`. -/
theorem addBystander_keepsOld [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (a : Ah) (k : ℕ)
    (hlen : ∀ s, (∀ as, (M.joint s).Charges as → as.length = n) ∧
      ∀ h, ∀ g ∈ M.goals h, ∀ as, (M.cond h g s).Charges as → as.length = n) :
    M.KeepsOldBehaviour (List.range k) (M.bystanderCond a) (M.bystanderJoint a) := by
  refine ⟨fun s => profileN_take_append a (hlen s).1, fun h g hg s => ?_,
    fun _ _ s => profileN_take_append a (hlen s).1⟩
  simp only [bystanderCond, Fin.val_castSucc, h.isLt, ↓reduceDIte, Fin.eta]
  exact profileN_take_append a ((hlen s).2 h g hg)

end RoundModel

/-! ### The capabilities and individual powers with a bystander -/

section Bystander

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- the goals of an old human `h` in the model with a bystander are its goals in `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the parameters of the model (implicit)
* `M`: the model
* `a`: the action of the added human
* `k`: the number of its goals
* `h`: the old human

The result is `(M.addBystander a k).goals h.castSucc = (M.goals h).map Sum.inl`. -/
theorem RoundModel.addBystander_goals_castSucc {n : ℕ} {St Ar Ah Γ K : Type}
    (M : RoundModel n St Ar Ah Γ K) (a : Ah) (k : ℕ) (h : Fin n) :
    (M.addBystander a k).goals h.castSucc = (M.goals h).map Sum.inl := by
  simp [RoundModel.addBystander, RoundModel.addHuman]

/-- the goals of the bystander are the labels `0, …, k − 1`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the parameters of the model (implicit)
* `M`: the model
* `a`: the action of the added human
* `k`: the number of its goals

The result is `(M.addBystander a k).goals (Fin.last n) = (List.range k).map Sum.inr`. -/
theorem RoundModel.addBystander_goals_last {n : ℕ} {St Ar Ah Γ K : Type}
    (M : RoundModel n St Ar Ah Γ K) (a : Ah) (k : ℕ) :
    (M.addBystander a k).goals (Fin.last n) = (List.range k).map Sum.inr := by
  simp [RoundModel.addBystander, RoundModel.addHuman]

/-- **`GACSim` for the bystander**: an old goal of an old human keeps its capability at every state
(the map is the identity; the step laws agree by `addHuman_stepLaw`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`
* `h`: the old human (implicit)
* `g`: its goal (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `x`: the state

The result is `C.val (M.addBystander a k) π h.castSucc (Sum.inl g) x = C.val M π h g x`. -/
theorem GACSim.addBystander (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    (a : Ah) {k : ℕ} (hk : 0 < k) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (x : St) :
    C.val (M.addBystander a k) π h.castSucc (Sum.inl g) x = C.val M π h g x := by
  have hM' : Adm (roundDomain ℝ) (M.addBystander a k) π :=
    ⟨RoundModel.addBystander_wf hM.1 a hk, hM.2⟩
  have hg' : Sum.inl g ∈ (M.addBystander a k).goals h.castSucc := by
    rw [RoundModel.addBystander_goals_castSucc]
    exact List.mem_map_of_mem hg
  refine GACSim h2 h3 h4 hM hM' hg hg' (fun _ => True) id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y _ hy _ => ?_) (fun _ _ _ _ _ _ => trivial) x trivial
  have e : Meas.map id (M.stepLaw π (M.cond h g) y).toFinsupp =
      (M.stepLaw π (M.cond h g) y).toFinsupp := by
    unfold Meas.map
    exact Finsupp.mapDomain_id
  rw [e]
  refine M.addHuman_stepLaw (fun _ => [a]) (List.range k) (fun _ _ => true) (M.bystanderCond a)
    (M.bystanderJoint a) π _ (M.cond h g) y ?_
  show ((M.bystanderCond a h.castSucc (Sum.inl g) y).map (List.take n)).toFinsupp = _
  simp only [RoundModel.bystanderCond, Fin.val_castSucc, h.isLt, ↓reduceDIte, Fin.eta]
  exact RoundModel.profileN_take_append a fun as has =>
    ((hM.1.cond_joint h g hg y hy).2 as has).1

/-- **the capabilities of an old human are kept** under the bystander, at every state.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`
* `h`: the old human
* `x`: the state

The result is `capProfile C (M.addBystander a k) π h.castSucc x = capProfile C M π h x`. -/
theorem addBystander_capProfile (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ)) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (a : Ah) {k : ℕ} (hk : 0 < k) (h : Fin n) (x : St) :
    capProfile C (M.addBystander a k) π h.castSucc x = capProfile C M π h x := by
  rw [capProfile, capProfile, RoundModel.addBystander_goals_castSucc, List.map_map]
  congr 1
  exact List.map_congr_left fun g hg => GACSim.addBystander h2 h3 h4 hM a hk hg x

/-- **the bystander's profile of capabilities is `k` times 1**: each of its goals contains every
state ((C3)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`
* `x`: the state

The result is `capProfile C (M.addBystander a k) π (Fin.last n) x = Multiset.replicate k 1`. -/
theorem addBystander_capProfile_last (h3 : AxiomC3 C (roundDomain ℝ)) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (a : Ah) {k : ℕ} (hk : 0 < k) (x : St) :
    capProfile C (M.addBystander a k) π (Fin.last n) x = Multiset.replicate k 1 := by
  have hM' : Adm (roundDomain ℝ) (M.addBystander a k) π :=
    ⟨RoundModel.addBystander_wf hM.1 a hk, hM.2⟩
  have hl : ((M.addBystander a k).goals (Fin.last n)).map
      (fun g => C.val (M.addBystander a k) π (Fin.last n) g x) = List.replicate k 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [RoundModel.addBystander_goals_last], fun c hc => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact gac_target h3 hM' hg (by
      rw [RoundModel.addBystander_goals_last] at hg
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
      rfl)
  rw [capProfile, hl, Multiset.coe_replicate]

/-- **the individual powers of the old humans are kept** under the bystander, where individual
power has a sum form `F (∑_g f(C^g))` on the Round domain (`IPSumForm`), at every state.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `f`, `F`: the generator and the outer function of the sum form (implicit)
* `hform`: `I` has the sum form `F (∑_g f(C^g))` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`
* `h`: the old human
* `x`: the state

The result is `I.val (M.addBystander a k) π h.castSucc x = I.val M π h x`. -/
theorem addBystander_ip (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) {f F : ℝ → ℝ} (hform : IPSumForm C I (roundDomain ℝ) f F)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (a : Ah) {k : ℕ} (hk : 0 < k) (h : Fin n) (x : St) :
    I.val (M.addBystander a k) π h.castSucc x = I.val M π h x := by
  rw [hform _ _ _ _ ⟨RoundModel.addBystander_wf hM.1 a hk, hM.2⟩, hform _ _ _ _ hM,
    RoundModel.addBystander_goals_castSucc, List.map_map]
  congr 2
  exact List.map_congr_left fun g hg => by
    simp only [Function.comp, GACSim.addBystander h2 h3 h4 hM a hk hg x]

/-- **the bystander's individual power is `λ ld k`**, where individual power has a sum form
`λ ld ∑_g φ(C^g)` with `φ 1 = 1` (as in `IPLogForm`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the sum form (implicit)
* `φ`: the generator of the sum form (implicit)
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `a`: the action of the added human
* `k`: the number of its goals (implicit)
* `hk`: `0 < k`
* `x`: the state

The result is `I.val (M.addBystander a k) π (Fin.last n) x = λ ld k`. -/
theorem addBystander_ip_last (h3 : AxiomC3 C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ}
    (hφ1 : φ 1 = 1) (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (a : Ah) {k : ℕ} (hk : 0 < k) (x : St) :
    I.val (M.addBystander a k) π (Fin.last n) x = lam * Real.logb 2 k := by
  have hM' : Adm (roundDomain ℝ) (M.addBystander a k) π :=
    ⟨RoundModel.addBystander_wf hM.1 a hk, hM.2⟩
  rw [hform _ _ _ _ hM']
  have hl : ((M.addBystander a k).goals (Fin.last n)).map
      (fun g => φ (C.val (M.addBystander a k) π (Fin.last n) g x)) = List.replicate k 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [RoundModel.addBystander_goals_last], fun c hc => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    rw [gac_target h3 hM' hg (by
      rw [RoundModel.addBystander_goals_last] at hg
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
      rfl), hφ1]
  rw [hl, List.sum_replicate, nsmul_eq_mul, mul_one]

end Bystander

/-! ### X4: realised profiles of individual powers, with a bystander -/

section Realised

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- the laws of the `n`-human profile model charge joint actions of its `n + 1` humans only, at
every state (the hypothesis of `addBystander_keepsOld`).

* `n`: one less than the number of humans
* `vss`: the list of the values of each human
* `qOf`: the probability chosen for each value
* `s`: the state

The result is that `joint s` and every `cond h g s`, `g` a goal of `h`, charge lists of length
`n + 1` only. -/
theorem profileNModel_lengths (n : ℕ) (vss : Fin (n + 1) → List ℝ)
    (qOf : ℝ → Set.Icc (0 : ℝ) 1) (s : ProfNSt n) :
    (∀ as, ((profileNModel n vss qOf).joint s).Charges as → as.length = n + 1) ∧
      ∀ h, ∀ g ∈ (profileNModel n vss qOf).goals h, ∀ as,
        ((profileNModel n vss qOf).cond h g s).Charges as → as.length = n + 1 :=
  ⟨fun as has => by
    obtain rfl := FinDist.Charges.of_pure has
    simp, fun h g _ as has => by
    obtain rfl := FinDist.Charges.of_pure has
    simp⟩

/-- **X4: every family of individual powers in `[0, ∞)` is realised at a state of a Round model,
and a bystander of power `λ ld k` can be added to it** (step X4 of
`notes/phase-a-ptl-findings.md`, Section 7; its Sections 6.1 and 6.2, step (4)). Where individual
power has the form of `IPLogForm`, `λ ld ∑_g φ(C^g)`, for every value `x h ≥ 0` of each of `n + 1`
humans there is an admissible model (`profileNModel`) at whose root the humans have the powers
`x`, and for every `k ≥ 1` the bystander with `k` goals of all states (`addBystander`, a case of
`addHuman`) gives an admissible model, keeps the believed behaviour of the old humans
(`KeepsOldBehaviour`, as (P4a) asks), keeps their powers and has the power `λ ld k`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: one less than the number of humans
* `xs`: the individual power to be realised for each human
* `hxs`: every `xs h` is at least 0

The result is the existence of a model `M` with `n + 1` humans such that `(M, unitPolicy)` is
admissible, `I_h(root) = xs h` for every `h`, and for every `k > 0`: `(M.addBystander none k,
unitPolicy)` is admissible, `M.KeepsOldBehaviour` holds for its data, the old humans keep their
powers at the root, and the added human has the power `λ ld k` there. -/
theorem profileN_realised (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n : ℕ)
    (xs : Fin (n + 1) → ℝ) (hxs : ∀ h, 0 ≤ xs h) :
    ∃ M : RoundModel (n + 1) (ProfNSt n) Unit (Option (Fin (n + 1) × ℕ))
        (Option (Fin (n + 1) × ℕ)) ℝ,
      Adm (roundDomain ℝ) M unitPolicy ∧ (∀ h, I.val M unitPolicy h .root = xs h) ∧
      ∀ k : ℕ, 0 < k → Adm (roundDomain ℝ) (M.addBystander none k) unitPolicy ∧
        M.KeepsOldBehaviour (List.range k) (M.bystanderCond none) (M.bystanderJoint none) ∧
        (∀ h, I.val (M.addBystander none k) unitPolicy h.castSucc .root = xs h) ∧
        I.val (M.addBystander none k) unitPolicy (Fin.last (n + 1)) .root =
          lam * Real.logb 2 k := by
  obtain ⟨vss, -, hI⟩ := profileNModel_ip_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform n xs hxs
  have hadm := profileNModel_adm n vss (gacInv C)
  refine ⟨profileNModel n vss (gacInv C), hadm, hI, fun k hk => ⟨⟨RoundModel.addBystander_wf
    hadm.1 none hk, hadm.2⟩, RoundModel.addBystander_keepsOld _ none k
    (profileNModel_lengths n vss (gacInv C)), fun h => ?_,
    addBystander_ip_last h3 hφ1 hform hadm none hk _⟩⟩
  rw [addBystander_ip (f := φ) (F := fun y => lam * Real.logb 2 y) h2 h3 h4 hform hadm none hk h,
    hI h]

/-- **every non-empty finite multiset of values in `[0, ∞)` is a realised profile of individual
powers** (`PPAt`, with some aggregate), where individual power has the form of `IPLogForm`: the
`n`-human profile model with `n + 1` the size of the multiset, all humans counted
(the note's Section 6.2, step (1)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `P`: the present aggregate power object (level P)
* `m`: the multiset (implicit)
* `hm`: `m` is not empty
* `hpos`: every entry of `m` is at least 0

The result is the existence of `v` with `PPAt I P (roundDomain ℝ) m v`. -/
theorem profileN_ppAt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (P : RoundPPObject ℝ) {m : Multiset ℝ} (hm : m ≠ 0) (hpos : ∀ x ∈ m, 0 ≤ x) :
    ∃ v, PPAt I P (roundDomain ℝ) m v := by
  obtain ⟨n, hn⟩ : ∃ n, m.toList.length = n + 1 := by
    have : m.toList.length ≠ 0 := by
      rw [Multiset.length_toList]
      exact fun h0 => hm (Multiset.card_eq_zero.1 h0)
    exact ⟨m.toList.length - 1, by omega⟩
  obtain ⟨vss, -, hI⟩ := profileNModel_ip_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform n
    (fun h => m.toList[h.val]'(by omega))
    (fun h => hpos _ (Multiset.mem_toList.1 (List.getElem_mem _)))
  refine ⟨_, n + 1, _, _, _, _, profileNModel n vss (gacInv C), unitPolicy, List.finRange (n + 1),
    .root, profileNModel_adm n vss (gacInv C), List.nodup_finRange _, by simp, ?_, rfl⟩
  rw [ipProfile, List.map_congr_left fun h _ => hI h]
  conv_rhs => rw [← Multiset.coe_toList m]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun j h₁ h₂ => ?_
  simp

end Realised

end SafeAgents

import Trial.Power.CompoundGeneric
import Trial.Power.DrawnRec
import Mathlib.Probability.StrongLaw

/-!
# A finer model of which only a law is known: the count tends to that of another unit of volume

For the axiom (GR) of the public note "A candidate power metric for a hierarchy of models": a model
is an approximation of finer ones, whose details nobody knows. Here the finer model is an object:
nature splits every landing of every model into `n` micro-landings of equal volume, between which
nobody can steer, and draws the shares of the probability at random.

* **The refined hierarchy** `Hierarchy.micro`: a state is a state with the number of a
  micro-landing; the number has no effect on what comes later. It is lawful and sound if the
  hierarchy is (`micro_lawful`, `micro_sound`).
* **Its count** (`count_micro`) is the count with the terms `shareTerm`: the term of a landing times
  the factor `n^(ζ−1) ∑ⱼ Pⱼ^ζ` of its shares `P` (`shareTerm_eq`).
* **The draw**: the shares of a landing are independent positive numbers with one law `ν`, divided
  by their sum (`sharesOf`, `IsSplit`). For gamma numbers this is the symmetric Dirichlet law.
* **One landing** (`tendsto_shareFactor`): for almost every draw its factor tends to
  `splitFactor ζ ν = E X^ζ / (E X)^ζ`, by the law of large numbers.
* **The count** (`Hierarchy.tendsto_count_micro`): for almost every draw the count of the refined
  hierarchy tends to the count of the coarse one, with the unit of volume
  `p₀ · splitFactor ζ ν ^ (1/(ζ−1))` in place of `p₀`. The draws at different landings may depend on
  each other in any way.

So the count of a model is, with a unit of volume fitted to the law, the limit of the counts of
almost all fine refinements of this kind, not only a lower bound of them. The unit depends on the
law, which has to be assumed. `RefineRandomFactor.lean` has the factor in examples,
`RefineRandomMean.lean` the mean over the draws for a fixed `n`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

variable {D H A Ar : Type}

/-! ### A model in which nature splits every landing -/

/-- **The contribution of the micro-landings of a waypoint** with volume `w` and discounted
probability `q`, for given shares: each has the volume `w/n`, and the human reaches the `j`-th one
with the probability `q Pⱼ` by aiming at the waypoint. `microTerm` is its mean.

* `n`: the number of micro-landings (implicit)
* `ζ`: the exponent
* `P`: the shares
* `w`, `q`: the volume and the probability

The result is a real number. -/
noncomputable def shareTerm {n : ℕ} (ζ : ℝ) (P : Fin n → ℝ) (w q : ℝ) : ℝ :=
  ∑ j, termReal ζ (w * (1 / n)) (q * P j)

/-- The factor of given shares: `∑ⱼ (1/n)^(1−ζ) Pⱼ^ζ`. `grFactor` is its mean.

* `n`: the number of micro-landings (implicit)
* `ζ`: the exponent
* `P`: the shares

The result is a real number. -/
noncomputable def shareFactor {n : ℕ} (ζ : ℝ) (P : Fin n → ℝ) : ℝ :=
  ∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ

/-- The contribution is the factor times the term of the waypoint.

* `n`: the number of micro-landings (implicit)
* `ζ`: the exponent
* `P`, `hP`: the shares, not negative (`P` implicit)
* `w`, `q`, `hw`, `hq`: the volume and the probability, not negative (the first two implicit)

The result is an equality. -/
theorem shareTerm_eq {n : ℕ} (ζ : ℝ) {P : Fin n → ℝ} (hP : ∀ j, 0 ≤ P j) {w q : ℝ} (hw : 0 ≤ w)
    (hq : 0 ≤ q) : shareTerm ζ P w q = shareFactor ζ P * termReal ζ w q := by
  rw [shareTerm, shareFactor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold termReal
  rw [Real.mul_rpow hw (by positivity), Real.mul_rpow hq (hP j)]
  ring

/-- A law on finitely many listed places.

* `ι`, `[Fintype ι]`, `β`: the list and the places (implicit)
* `p`, `h0`, `h1`: the probabilities (`p` implicit)
* `f`: the places

The result is that the sum of the point masses is a probability. -/
theorem isProb_sum_pure {ι β : Type} [Fintype ι] {p : ι → ℝ} (h0 : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (f : ι → β) : Meas.IsProb (∑ j, p j • Meas.pure (f j) : Meas ℝ β) := by
  classical
  constructor
  · intro b
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) ?_
    rw [Meas.pure, Finsupp.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · have hsum : ∀ s : Finset ι, (∑ j ∈ s, p j • Meas.pure (f j) : Meas ℝ β).mass =
        ∑ j ∈ s, p j := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, Meas.mass_eq_expect, Meas.expect_zero]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, Meas.mass_eq_expect,
          Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul,
          mul_one]
    rw [hsum, h1]

/-- **The model in which nature splits every landing** `x'` of a move from `x` into `n`
micro-landings `(x', j)`: each has the `n`-th part of the volume, and the `j`-th one gets the share
`P x x' j` of every probability of `x'`, whatever anybody does. After the move the label `j` is
forgotten, so nobody can steer between the micro-landings, and nothing depends on them later.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model
* `n`: the number of micro-landings
* `P`: the shares

The result is a model on the states with a label. -/
noncomputable def WayModel.micro {X : Type} (M : WayModel ℝ D H A Ar X) (n : ℕ)
    (P : X → X → Fin n → ℝ) : WayModel ℝ D H A Ar (X × Fin n) where
  terminal z := M.terminal z.1
  stateW z := M.stateW z.1 * (1 / n)
  actW := M.actW
  ways h z := (M.ways h z.1 ×ˢ Finset.univ).map
    ⟨fun yj => (yj.1.1, (yj.1.2, yj.2)), fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Prod.ext hab.1 hab.2.1) hab.2.2⟩
  aimLaw h z y := P z.1 y.2.1 y.2.2 • M.aimLaw h z.1 (y.1, y.2.1)
  moveLaw z := (M.moveLaw z.1).bind fun dx => ∑ j, P z.1 dx.2 j • Meas.pure (dx.1, (dx.2, j))
  robotMenu z := M.robotMenu z.1
  moveLawOf z a := (M.moveLawOf z.1 a).bind fun dx =>
    ∑ j, P z.1 dx.2 j • Meas.pure (dx.1, (dx.2, j))
  rank z := M.rank z.1

namespace Hierarchy

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **The hierarchy in which nature splits every landing** of every model. A situation that is
entered by a hand-over gets the label 0.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `n`, `[NeZero n]`: the number of micro-landings, not 0
* `P`: the shares in each model

The result is a hierarchy on the states with a label. -/
noncomputable def micro (Hy : Hierarchy ℝ D H A Ar ι St) (n : ℕ) [NeZero n]
    (P : (i : ι) → St i → St i → Fin n → ℝ) :
    Hierarchy ℝ D H A Ar ι fun i => St i × Fin n where
  model i := (Hy.model i).micro n (P i)
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter i z := (Hy.enter i z.1).map fun cμ => ⟨cμ.1, Meas.map (fun x => (x, 0)) cμ.2⟩
  exit c z := Meas.map (fun x => (x, 0)) (Hy.exit c z.1)
  rank s := Hy.rank (s.map fun iz => ⟨iz.1, iz.2.1⟩)

/-- The situation without its labels.

* `ι`, `St`: the models and their states (implicit)
* `n`: the number of labels (implicit)
* `s`: the situation with labels

The result is a situation of the coarse hierarchy. -/
def forget {n : ℕ} (s : Sit ι fun i => St i × Fin n) : Sit ι St :=
  s.map fun iz => ⟨iz.1, iz.2.1⟩

/-- The situation with the label 0 everywhere.

* `ι`, `St`: the models and their states (implicit)
* `n`, `[NeZero n]`: the number of labels, not 0
* `s`: the situation

The result is a situation of the refined hierarchy. -/
def label (n : ℕ) [NeZero n] (s : Sit ι St) : Sit ι fun i => St i × Fin n :=
  s.map fun ix => ⟨ix.1, (ix.2, 0)⟩

/-- The labels can be put on and taken off.

* `ι`, `St`: the models and their states (implicit)
* `n`, `[NeZero n]`: the number of labels, not 0
* `s`: the situation

The result is an equality. -/
theorem forget_label (n : ℕ) [NeZero n] (s : Sit ι St) : forget (label n s) = s := by
  unfold forget label
  rw [List.map_map]
  exact List.map_id s

variable {n : ℕ} [NeZero n] {P : (i : ι) → St i → St i → Fin n → ℝ}

/-- **The hand-overs of the refined hierarchy are those of the coarse one.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`, `P`: the refined hierarchy (implicit)
* `s`: a situation with labels

The result is an equality of laws, after the labels are forgotten. -/
theorem hand_micro (s : Sit ι fun i => St i × Fin n) :
    ((Hy.micro n P).hand s).map (Meas.map forget) = Hy.hand (forget s) := by
  cases s with
  | nil => rfl
  | cons iz up =>
    obtain ⟨i, x, j⟩ := iz
    show Option.map _ (if (Hy.model i).terminal x then _ else _) =
      if (Hy.model i).terminal x then _ else _
    split_ifs with ht
    · cases up with
      | nil => rfl
      | cons kz up' =>
        exact congrArg some ((Meas.map_map _ _ _).trans (Meas.map_map _ _ _))
    · show Option.map _ (Option.map _ (Option.map _ (Hy.enter i x))) = Option.map _ (Hy.enter i x)
      cases Hy.enter i x with
      | none => rfl
      | some cμ =>
        exact congrArg some ((Meas.map_map _ _ _).trans (Meas.map_map _ _ _))

/-- The refined hierarchy is lawful if the coarse one is.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`: the hierarchy (implicit)
* `hl`: the coarse hierarchy is lawful
* `P`: the shares

The result is `(Hy.micro n P).Lawful`. -/
theorem micro_lawful (hl : Hy.Lawful) (P : (i : ι) → St i → St i → Fin n → ℝ) :
    (Hy.micro n P).Lawful where
  hand s μ hμ s' hs' := by
    classical
    cases s with
    | nil => exact absurd hμ (by simp [hand])
    | cons iz up =>
      obtain ⟨i, x, j⟩ := iz
      show Hy.rank (forget s') < Hy.rank (⟨i, x⟩ :: forget up)
      change (if (Hy.model i).terminal x then _ else _) = some μ at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [exitStep])
        | cons kz up' =>
          have e : (Hy.micro n P).exitStep i (x, j) (kz :: up') = some (Meas.map
              (fun x' => (⟨Hy.parent i, (x', 0)⟩ : Σ i, St i × Fin n) :: up') (Hy.exit i x)) :=
            congrArg some (Meas.map_map _ _ _)
          rw [e] at hμ
          rw [← Option.some.inj hμ] at hs'
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          refine hl.hand (⟨i, x⟩ :: forget (kz :: up')) (Meas.map
            (fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i) :: forget up') (Hy.exit i x)) ?_ _ ?_
          · show (if (Hy.model i).terminal x then _ else _) = _
            rw [ite_eq_left ht]
            rfl
          · have hinj : Function.Injective
                fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i) :: forget up' := fun a b hab => by
              simpa using hab
            show _ ∈ (Finsupp.mapDomain _ _).support
            rw [Finsupp.mapDomain_support_of_injective hinj]
            exact Finset.mem_image_of_mem _ hx'
      · cases he : Hy.enter i x with
        | none =>
          have e : (Hy.micro n P).enterStep i (x, j) up = none := by
            show Option.map _ (Option.map _ (Hy.enter i x)) = none
            rw [he]
            rfl
          rw [e] at hμ
          exact absurd hμ (by simp)
        | some cμ =>
          have e : (Hy.micro n P).enterStep i (x, j) up = some (Meas.map
              (fun z => (⟨cμ.1, (z, 0)⟩ : Σ i, St i × Fin n) :: ⟨i, (x, j)⟩ :: up) cμ.2) := by
            show Option.map _ (Option.map _ (Hy.enter i x)) = _
            rw [he]
            exact congrArg some (Meas.map_map _ _ _)
          rw [e] at hμ
          rw [← Option.some.inj hμ] at hs'
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          refine hl.hand (⟨i, x⟩ :: forget up) (Meas.map
            (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: forget up) cμ.2) ?_ _ ?_
          · show (if (Hy.model i).terminal x then _ else _) = _
            rw [ite_eq_right ht]
            show Option.map _ (Hy.enter i x) = _
            rw [he]
            rfl
          · have hinj : Function.Injective
                fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: forget up := fun a b hab => by
              simpa using hab
            show _ ∈ (Finsupp.mapDomain _ _).support
            rw [Finsupp.mapDomain_support_of_injective hinj]
            exact Finset.mem_image_of_mem _ hz
  way i z up hh ht h y hy := by
    obtain ⟨⟨y₀, j⟩, hy₀, rfl⟩ := Finset.mem_map.1 hy
    refine hl.way i z.1 (forget up) ?_ ht h y₀ (Finset.mem_product.1 hy₀).1
    have h1 := hand_micro (Hy := Hy) (P := P) (⟨i, z⟩ :: up)
    rw [hh] at h1
    exact h1.symm
  model_rank i z ht h y hy := by
    obtain ⟨⟨y₀, j⟩, hy₀, rfl⟩ := Finset.mem_map.1 hy
    exact hl.model_rank i z.1 ht h y₀ (Finset.mem_product.1 hy₀).1

/-- The refined hierarchy is sound if the coarse one is and the shares are probabilities.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`, `P`: the refined hierarchy (implicit)
* `hs`: the coarse hierarchy is sound
* `hP`: the shares are not negative and add up to 1

The result is `(Hy.micro n P).Sound`. -/
theorem micro_sound (hs : Hy.Sound)
    (hP : ∀ i x x', (∀ j, 0 ≤ P i x x' j) ∧ ∑ j, P i x x' j = 1) : (Hy.micro n P).Sound where
  model i := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hsplit : ∀ {μ : Meas ℝ (D × St i)}, μ.IsProb → ∀ x, Meas.IsProb
        (μ.bind fun dx => ∑ j, P i x dx.2 j • Meas.pure (dx.1, (dx.2, j))) := fun hμ x =>
      hμ.bind fun dx _ => isProb_sum_pure (hP i x dx.2).1 (hP i x dx.2).2 _
    refine ⟨fun z => mul_pos ((hs.model i).stateW_pos z.1) (by positivity),
      (hs.model i).actW_pos, fun h z y => ?_, fun z hz => hsplit ((hs.model i).move_prob z.1 hz) _,
      fun z hz => (hs.model i).menu_nonempty z.1 hz,
      fun z hz a ha => hsplit ((hs.model i).moveOf_prob z.1 hz a ha) _⟩
    obtain ⟨h0, h1⟩ := (hs.model i).aim_sub h z.1 (y.1, y.2.1)
    have hle : P i z.1 y.2.1 y.2.2 ≤ 1 := (hP i z.1 y.2.1).2 ▸
      Finset.single_le_sum (fun j _ => (hP i z.1 y.2.1).1 j) (Finset.mem_univ _)
    refine ⟨fun d => mul_nonneg ((hP i z.1 y.2.1).1 _) (h0 d), ?_⟩
    show Meas.mass (P i z.1 y.2.1 y.2.2 • (Hy.model i).aimLaw h z.1 (y.1, y.2.1)) ≤ 1
    rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, smul_eq_mul]
    exact (mul_le_mul hle h1 (Finset.sum_nonneg fun d _ => h0 d) zero_le_one).trans (one_mul 1).le
  humans_pos := hs.humans_pos
  enter_prob i z cμ h := by
    obtain ⟨cμ₀, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (hs.enter_prob i z.1 cμ₀ h1).map _
  exit_prob c e he := (hs.exit_prob c e.1 he).map _

/-! ### The count as a recursion with drawn coefficients -/

/-- The waypoints in all situations: the state of the finest model, the rest of the situation, and
the waypoint of the move from there.

* `A`: the actions of the humans
* `ι`: the models (implicit)
* `St`: their states

The result is a type. -/
abbrev Way (A : Type) {ι : Type} (St : ι → Type) : Type :=
  Σ ix : (Σ i, St i), Sit ι St × (Option A × St ix.1)

/-- **The recursion of the count of one human**, with a coefficient for each waypoint.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `Vbar`: the values at the edge
* `h`: the human

The result is a recursion on the situations. -/
noncomputable def drawnRec (Hy : Hierarchy ℝ D H A Ar ι St) (Vbar : H → Sit ι St → ℝ) (h : H) :
    DrawnRec (Sit ι St) (Way A St) where
  rank := Hy.rank
  const := Hy.countConst (Vbar h)
  base s := (Hy.hand s).getD 0
  moves s := if (Hy.hand s).isSome then ∅ else
    match s with
    | [] => ∅
    | ix :: up => if (Hy.model ix.1).terminal ix.2 then ∅ else
        ((Hy.model ix.1).ways h ix.2).map ⟨fun y => ⟨ix, up, y⟩, fun a b hab => by simpa using hab⟩
  dst j := ⟨j.1.1, j.2.2.2⟩ :: j.2.1

/-- Every step of this recursion lowers the rank.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `Vbar`, `h`: the values at the edge and the human

The result is `(Hy.drawnRec Vbar h).Ok`. -/
theorem drawnRec_ok (hl : Hy.Lawful) (Vbar : H → Sit ι St → ℝ) (h : H) :
    (Hy.drawnRec Vbar h).Ok where
  base_lt s s' hs' := by
    change s' ∈ ((Hy.hand s).getD 0).support at hs'
    cases hμ : Hy.hand s with
    | none =>
      rw [hμ] at hs'
      exact absurd hs' (by simp)
    | some μ =>
      rw [hμ] at hs'
      exact hl.hand s μ hμ s' hs'
  dst_lt s j hj := by
    change j ∈ (if (Hy.hand s).isSome then ∅ else _) at hj
    cases hμ : Hy.hand s with
    | some μ => simp [hμ] at hj
    | none =>
      rw [hμ] at hj
      cases s with
      | nil => simp at hj
      | cons ix up =>
        change j ∈ (if (Hy.model ix.1).terminal ix.2 then ∅ else _) at hj
        split_ifs at hj with ht
        · simp at hj
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hj
          exact hl.way ix.1 ix.2 up hμ (by simpa using ht) h y hy

/-- The rows of the recursion at a situation without a hand-over.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `Vbar`, `h`: the recursion (implicit)
* `ix`, `up`: the situation (implicit)
* `hh`, `ht`: no hand-over takes place there, and the state of the finest model is not terminal
* `t`: the coefficients

The result is the sum over the waypoints. -/
theorem drawnRec_kern_move {Vbar : H → Sit ι St → ℝ} {h : H} {ix : Σ i, St i} {up : Sit ι St}
    (hh : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false)
    (t : Way A St → ℝ) : (Hy.drawnRec Vbar h).kern t (ix :: up) =
      ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        t ⟨ix, up, y⟩ • Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  show (Hy.hand (ix :: up)).getD 0 + ∑ j ∈ (if (Hy.hand (ix :: up)).isSome then ∅ else
    (if (Hy.model ix.1).terminal ix.2 then ∅ else _)), _ = _
  rw [hh, ht]
  simp only [Option.getD_none, zero_add, Option.isSome_none, Bool.false_eq_true, ite_false,
    Finset.sum_map]
  rfl

/-- **The count is a value of this recursion**, with the terms of the waypoints as coefficients.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `T`, `p₀`, `disc`: the term, the unit of volume and the discount
* `Vbar`, `h`: the values at the edge and the human

The result is an equality of functions. -/
theorem count_eq_drawn (Hy : Hierarchy ℝ D H A Ar ι St) (T : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) : Hy.count T p₀ disc Vbar h =
      (Hy.drawnRec Vbar h).value fun j => T ((Hy.model j.1.1).wayW h j.2.2 / p₀)
        ((Hy.model j.1.1).aimQ disc h j.1.2 j.2.2) := by
  have e : Hy.countKern T p₀ disc h = (Hy.drawnRec Vbar h).kern fun j =>
      T ((Hy.model j.1.1).wayW h j.2.2 / p₀) ((Hy.model j.1.1).aimQ disc h j.1.2 j.2.2) := by
    funext s
    cases hμ : Hy.hand s with
    | some μ =>
      show (Hy.hand s).getD _ = (Hy.hand s).getD 0 + ∑ j ∈ (if (Hy.hand s).isSome then ∅ else _), _
      rw [hμ]
      simp
    | none =>
      cases s with
      | nil =>
        show (Hy.hand []).getD _ = (Hy.hand []).getD 0 +
          ∑ j ∈ (if (Hy.hand []).isSome then ∅ else ∅), _
        simp [hand, moveKern]
      | cons ix up =>
        cases ht : (Hy.model ix.1).terminal ix.2 with
        | true =>
          show (Hy.hand (ix :: up)).getD (if _ then _ else _) = (Hy.hand (ix :: up)).getD 0 +
            ∑ j ∈ (if (Hy.hand (ix :: up)).isSome then ∅ else (if _ then ∅ else _)), _
          rw [hμ, ht]
          simp
        | false =>
          rw [drawnRec_kern_move hμ ht]
          show (Hy.hand (ix :: up)).getD (if _ then _ else _) = _
          rw [hμ, ht]
          rfl
  unfold count
  rw [e]
  rfl

/-- **The count of the refined hierarchy**: it is the value of the same recursion, with the
contributions of the micro-landings of each waypoint as coefficients.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`: the hierarchy (implicit)
* `hl`: the hierarchy is lawful
* `P`: the shares
* `ζ`, `p₀`, `disc`: the exponent, the unit of volume and the discount
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation with labels

The result is an equality. -/
theorem count_micro (hl : Hy.Lawful) (P : (i : ι) → St i → St i → Fin n → ℝ) (ζ p₀ : ℝ)
    (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).count (termReal ζ) p₀ disc (fun h s => Vbar h (forget s)) h s =
      (Hy.drawnRec Vbar h).value (fun j => shareTerm ζ (P j.1.1 j.1.2 j.2.2.2)
        ((Hy.model j.1.1).wayW h j.2.2 / p₀) ((Hy.model j.1.1).aimQ disc h j.1.2 j.2.2))
        (forget s) := by
  have hl' := micro_lawful hl P
  have hc : (Hy.micro n P).countConst (fun s => Vbar h (forget s)) =
      Hy.countConst (Vbar h) ∘ forget := by
    funext s
    have h1 : ((Hy.micro n P).hand s).isSome = (Hy.hand (forget s)).isSome := by
      rw [← hand_micro (Hy := Hy) (P := P) s, Option.isSome_map]
    show (if ((Hy.micro n P).hand s).isSome then _ else _) =
      if (Hy.hand (forget s)).isSome then _ else _
    rw [h1]
    cases s <;> rfl
  unfold count
  rw [hc]
  refine congrFun (linSolve_lump forget
    ((Hy.micro n P).countKern_rankDecreasing hl'.hand hl'.way _ _ _ _)
    (DrawnRec.rankDecreasing (drawnRec_ok hl Vbar h) _) _ fun s => ?_) s
  have h1 := hand_micro (Hy := Hy) (P := P) s
  cases hμ : (Hy.micro n P).hand s with
  | some μ =>
    rw [hμ] at h1
    show Meas.map forget (((Hy.micro n P).hand s).getD _) = (Hy.hand (forget s)).getD 0 +
      ∑ j ∈ (if (Hy.hand (forget s)).isSome then ∅ else _), _
    rw [hμ, ← h1]
    simp
  | none =>
    rw [hμ] at h1
    replace h1 : Hy.hand (forget s) = none := h1.symm
    cases s with
    | nil =>
      change Hy.hand [] = none at h1
      show Meas.map forget (((Hy.micro n P).hand []).getD 0) = (Hy.hand []).getD 0 +
        ∑ j ∈ (if (Hy.hand []).isSome then ∅ else ∅), _
      rw [hμ, h1]
      simp [Meas.map]
    | cons iz up =>
      obtain ⟨i, x, k⟩ := iz
      cases ht : (Hy.model i).terminal x with
      | true =>
        show Meas.map forget (((Hy.micro n P).hand _).getD
          (if (Hy.model i).terminal x then 0 else _)) =
          (Hy.hand (⟨i, x⟩ :: forget up)).getD 0 +
            ∑ j ∈ (if (Hy.hand (⟨i, x⟩ :: forget up)).isSome then ∅ else
              (if (Hy.model i).terminal x then ∅ else _)), _
        change Hy.hand (⟨i, x⟩ :: forget up) = none at h1
        rw [hμ, h1, ht]
        simp [Meas.map]
      | false =>
        refine Eq.trans ?_ (drawnRec_kern_move (ix := ⟨i, x⟩) (up := forget up) h1 ht _).symm
        show Meas.map forget (((Hy.micro n P).hand _).getD
          (if (Hy.model i).terminal x then 0 else _)) = _
        rw [hμ, ht]
        show Meas.map forget (∑ y ∈ ((Hy.model i).micro n (P i)).ways h (x, k), _) = _
        rw [Meas.map, Finsupp.mapDomain_finsetSum]
        show ∑ y ∈ ((Hy.model i).ways h x ×ˢ Finset.univ).map _, _ = _
        rw [Finset.sum_map, Finset.sum_product]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [shareTerm, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.mapDomain_smul]
        have e1 : ((Hy.model i).micro n (P i)).wayTerm (termReal ζ) p₀ disc h (x, k)
            (y.1, (y.2, j)) = termReal ζ ((Hy.model i).wayW h y / p₀ * (1 / n))
              ((Hy.model i).aimQ disc h x y * P i x y.2 j) := by
          show termReal ζ (y.1.elim 1 ((Hy.model i).actW h) * ((Hy.model i).stateW y.2 * (1 / n)) /
            p₀) (Meas.expect (P i x y.2 j • (Hy.model i).aimLaw h x (y.1, y.2)) disc) = _
          rw [Meas.expect_smul, smul_eq_mul, mul_comm (P i x y.2 j)]
          congr 1
          show _ = y.1.elim 1 ((Hy.model i).actW h) * (Hy.model i).stateW y.2 / p₀ * (1 / n)
          ring
        exact congrArg₂ (· • ·) e1 Finsupp.mapDomain_single

end Hierarchy

/-! ### Shares in proportion to numbers drawn by one law -/

/-- **A random split**: positive numbers `G₀, G₁, …`, drawn independently of each other by the law
`ν`. The shares of `n` micro-landings are in proportion to the first `n` numbers.

* `Ω`, `[MeasurableSpace Ω]`: the chances (implicit)
* `μ`: their law
* `ν`: the law of each number
* `G`: the numbers

The result is a proposition with three parts. -/
structure IsSplit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ν : Measure ℝ)
    (G : ℕ → Ω → ℝ) : Prop where
  /-- the numbers are measurable -/
  meas : ∀ k, AEMeasurable (G k) μ
  /-- each has the law `ν` -/
  law : ∀ k, μ.map (G k) = ν
  /-- any two are independent -/
  indep : Pairwise fun k l => IndepFun (G k) (G l) μ

/-- The shares in proportion to the first `n` of the numbers.

* `g`: the numbers
* `n`: how many shares there are
* `j`: which of them

The result is a real, the share `j`. -/
noncomputable def sharesOf (g : ℕ → ℝ) (n : ℕ) (j : Fin n) : ℝ := g j / ∑ k : Fin n, g k

/-- Shares of positive numbers are probabilities.

* `g`, `hg`: the numbers, positive (`g` implicit)
* `n`, `[NeZero n]`: how many shares there are, not 0

The result has two parts. -/
theorem sharesOf_prob {g : ℕ → ℝ} (hg : ∀ k, 0 < g k) (n : ℕ) [NeZero n] :
    (∀ j, 0 ≤ sharesOf g n j) ∧ ∑ j, sharesOf g n j = 1 := by
  have h : 0 < ∑ k : Fin n, g k := Finset.sum_pos (fun k _ => hg k) Finset.univ_nonempty
  exact ⟨fun j => div_nonneg (hg j).le h.le, by
    unfold sharesOf
    rw [← Finset.sum_div, div_self h.ne']⟩

/-- **The factor of a fine random split**: `E G^ζ / (E G)^ζ`, the mean of the `ζ`-th power of the
ratio "share of the probability to share of the volume" of a micro-landing, `G / E G`.

* `ζ`: the exponent
* `ν`: the law of the numbers

The result is a real number. -/
noncomputable def splitFactor (ζ : ℝ) (ν : Measure ℝ) : ℝ := (∫ x, x ^ ζ ∂ν) / (∫ x, x ∂ν) ^ ζ

/-- The mean of a function with positive values is positive.

* `Y`, `[MeasurableSpace Y]`, `ν`, `[IsProbabilityMeasure ν]`: a law (implicit)
* `f`, `h0`, `hi`: a function that is positive almost everywhere and has a mean (`f` implicit)

The result is an inequality. -/
theorem integral_pos_of_pos {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {f : Y → ℝ} (h0 : ∀ᵐ x ∂ν, 0 < f x) (hi : Integrable f ν) :
    0 < ∫ x, f x ∂ν := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae (h0.mono fun x hx => hx.le)) fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun x hx => hx.le) hi).1 h.symm
  obtain ⟨x, hx, hx'⟩ := (h0.and h1).exists
  exact hx.ne' hx'

/-- **The law of large numbers for a random split**: the factor of `n` shares tends to
`E G^ζ / (E G)^ζ`, almost surely.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`, `G`: the chances, the law of the
  numbers and the numbers (implicit)
* `hG`: the numbers are a random split by `ν`
* `hν`: they are positive
* `ζ`, `h1`, `hζ`: an exponent; the numbers and their `ζ`-th powers have a mean (`ζ` implicit)

The result is the convergence, almost surely. -/
theorem tendsto_shareFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {G : ℕ → Ω → ℝ} (hG : IsSplit μ ν G) (hν : ∀ᵐ x ∂ν, 0 < x) {ζ : ℝ}
    (h1 : Integrable (fun x => x) ν) (hζ : Integrable (fun x => x ^ ζ) ν) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => shareFactor ζ (sharesOf (fun k => G k ω) (n + 1))) atTop
      (𝓝 (splitFactor ζ ν)) := by
  have hpow : Measurable fun x : ℝ => x ^ ζ := measurable_id.pow_const ζ
  have hpos : ∀ᵐ ω ∂μ, ∀ k, 0 < G k ω := ae_all_iff.2 fun k => by
    have h := hν
    rw [← hG.law k] at h
    exact ae_of_ae_map (hG.meas k) h
  -- the strong law, for the numbers and for their powers
  have hid : ∀ k, IdentDistrib (G k) (G 0) μ μ := fun k =>
    ⟨hG.meas k, hG.meas 0, by rw [hG.law k, hG.law 0]⟩
  have key : ∀ f : ℝ → ℝ, Measurable f → Integrable f ν → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (G k ω)) / n) atTop (𝓝 (∫ x, f x ∂ν)) := by
    intro f hf hi
    have hi' : Integrable (fun ω => f (G 0 ω)) μ := by
      have h := hi
      rw [← hG.law 0] at h
      exact h.comp_aemeasurable (hG.meas 0)
    have h := strong_law_ae_real (fun k ω => f (G k ω)) hi'
      (fun k l hkl => (hG.indep hkl).comp hf hf) fun k => (hid k).comp hf
    have e : ∫ ω, f (G 0 ω) ∂μ = ∫ x, f x ∂ν := by
      rw [← hG.law 0, integral_map (hG.meas 0) hf.aestronglyMeasurable]
    rwa [e] at h
  have hm := integral_pos_of_pos hν h1
  filter_upwards [hpos, key _ measurable_id h1, key _ hpow hζ] with ω h0 l1 l2
  have l3 := (l2.div (l1.rpow_const (Or.inl hm.ne')) (Real.rpow_pos_of_pos hm ζ).ne').comp
    (tendsto_add_atTop_nat 1)
  refine l3.congr fun n => ?_
  have hS : 0 < ∑ k ∈ Finset.range (n + 1), G k ω :=
    Finset.sum_pos (fun k _ => h0 k) ⟨0, by simp⟩
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  show (∑ k ∈ Finset.range (n + 1), G k ω ^ ζ) / ((n + 1 : ℕ) : ℝ) /
    ((∑ k ∈ Finset.range (n + 1), G k ω) / ((n + 1 : ℕ) : ℝ)) ^ ζ = _
  rw [shareFactor]
  simp only [sharesOf]
  have e1 : ∑ k : Fin (n + 1), G k ω = ∑ k ∈ Finset.range (n + 1), G k ω :=
    (Finset.sum_range fun k => G k ω).symm
  have e2 : ∀ j : Fin (n + 1), (G j ω / ∑ k ∈ Finset.range (n + 1), G k ω) ^ ζ =
      G j ω ^ ζ / (∑ k ∈ Finset.range (n + 1), G k ω) ^ ζ := fun j =>
    Real.div_rpow (h0 j).le hS.le ζ
  simp only [e1, e2]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_range fun k => G k ω ^ ζ,
    Real.div_rpow hS.le hn.le, one_div, Real.inv_rpow hn.le, Real.rpow_sub hn, Real.rpow_one]
  have h2 := (Real.rpow_pos_of_pos hn ζ).ne'
  have h3 := (Real.rpow_pos_of_pos hS ζ).ne'
  field_simp

namespace Hierarchy

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **Every waypoint has a volume and a discounted probability that are not negative.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `disc`, `hd`: the discount, not negative (`disc` implicit)
* `h`, `i`, `x`, `y`: the human, the model, the state and the waypoint

The result has two parts. -/
theorem way_nonneg (hs : Hy.Sound) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (h : H) (i : ι) (x : St i)
    (y : Option A × St i) : 0 ≤ (Hy.model i).wayW h y ∧ 0 ≤ (Hy.model i).aimQ disc h x y := by
  refine ⟨mul_nonneg ?_ ((hs.model i).stateW_pos y.2).le,
    Meas.expect_nonneg ((hs.model i).aim_sub h x y).1 fun d _ => hd d⟩
  cases y.1 with
  | none => exact zero_le_one
  | some a => exact ((hs.model i).actW_pos h a).le

/-- A factor on all terms is a change of the unit of volume, also for `ζ = 1` if the factor is 1.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `C`, `ζ`, `hC`, `h1`: a positive factor and the exponent; for `ζ = 1` the factor is 1 (the first
  two implicit)
* `p₀`, `hp`: the unit of volume, positive (`p₀` implicit)
* `disc`, `hd`: the discount, not negative (`disc` implicit)
* `Vbar`, `h`: the values at the edge and the human

The result is an equality of functions. -/
theorem count_factor (hs : Hy.Sound) {C ζ : ℝ} (hC : 0 < C) (h1 : ζ = 1 → C = 1) {p₀ : ℝ}
    (hp : 0 < p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → Sit ι St → ℝ) (h : H) :
    Hy.count (fun w q => C * termReal ζ w q) p₀ disc Vbar h =
      Hy.count (termReal ζ) (p₀ * C ^ (1 / (ζ - 1))) disc Vbar h := by
  by_cases hζ : ζ = 1
  · rw [h1 hζ, Real.one_rpow, mul_one]
    simp only [one_mul]
  · exact count_yardstick hs (fun _ _ _ _ => rfl) hζ hC hp hd Vbar h

/-- **A coarse model approximates almost every fine random refinement of it.** Nature splits every
landing of every model into `n` micro-landings between which nobody can steer, with shares in
proportion to positive numbers drawn by one law `ν`. For `n → ∞` the count of the refined hierarchy
tends, almost surely, to the count of the coarse one with the unit of volume `p₀ C^(1/(ζ−1))` in
place of `p₀`, where `C = E G^ζ / (E G)^ζ` (`splitFactor`). The draws at different landings may
depend on each other in any way.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: it is lawful and its data are sound
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the chances (implicit)
* `ν`, `[IsProbabilityMeasure ν]`, `hν`: the law of the numbers, which are positive (`ν` implicit)
* `ζ`, `h1`, `hζ`: the exponent; the numbers and their `ζ`-th powers have a mean (`ζ` implicit)
* `G`, `hG`: the numbers for each landing of each model (`G` implicit)
* `p₀`, `hp`, `disc`, `hd`: the unit of volume, positive, and the discount, not negative (`p₀`,
  `disc` implicit)
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation

The result is the convergence at the situation `s`, almost surely. -/
theorem tendsto_count_micro (hl : Hy.Lawful) (hs : Hy.Sound) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 < x) {ζ : ℝ}
    (h1 : Integrable (fun x => x) ν) (hζ : Integrable (fun x => x ^ ζ) ν)
    {G : (i : ι) → St i → St i → ℕ → Ω → ℝ} (hG : ∀ i x x', IsSplit μ ν (G i x x')) {p₀ : ℝ}
    (hp : 0 < p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → Sit ι St → ℝ) (h : H)
    (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).count (termReal ζ)
        p₀ disc (fun h s => Vbar h (forget s)) h (label (n + 1) s)) atTop
      (𝓝 (Hy.count (termReal ζ) (p₀ * splitFactor ζ ν ^ (1 / (ζ - 1))) disc Vbar h s)) := by
  have hm := integral_pos_of_pos hν h1
  have hC : 0 < splitFactor ζ ν := div_pos
    (integral_pos_of_pos (hν.mono fun x hx => Real.rpow_pos_of_pos hx ζ) hζ)
    (Real.rpow_pos_of_pos hm ζ)
  have hC1 : ζ = 1 → splitFactor ζ ν = 1 := by
    rintro rfl
    simp only [splitFactor, Real.rpow_one]
    exact div_self hm.ne'
  rw [← count_factor hs hC hC1 hp hd, count_eq_drawn]
  simp only [count_micro hl, forget_label]
  refine DrawnRec.tendsto_value (drawnRec_ok hl Vbar h) (fun j => ?_) s
  obtain ⟨hw, hq⟩ := way_nonneg hs hd h j.1.1 j.1.2 j.2.2
  have hpos : ∀ᵐ ω ∂μ, ∀ k, 0 < G j.1.1 j.1.2 j.2.2.2 k ω := ae_all_iff.2 fun k => by
    have h := hν
    rw [← (hG j.1.1 j.1.2 j.2.2.2).law k] at h
    exact ae_of_ae_map ((hG j.1.1 j.1.2 j.2.2.2).meas k) h
  filter_upwards [hpos, tendsto_shareFactor (hG j.1.1 j.1.2 j.2.2.2) hν h1 hζ] with ω h0 hlim
  refine (hlim.mul_const _).congr fun n => ?_
  exact (shareTerm_eq ζ (sharesOf_prob h0 (n + 1)).1 (div_nonneg hw hp.le) hq).symm

end Hierarchy

end SafeAgents

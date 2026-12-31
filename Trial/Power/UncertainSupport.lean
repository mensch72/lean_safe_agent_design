import Trial.Power.UncertainLearning

/-!
# Uncertain models with infinitely many models of finite support

`Trial/Power/UncertainLearning.lean` assumes `[Fintype M]` for the models.  Here we allow an
arbitrary type `M` of models, finite or infinite, whose belief `p : M → ℝ` is supported on a finite
set `S : Finset M` (`IsLawOn S p`).  Every sum over the models is taken over `S`, so only finitely
many terms occur, and all the earlier definitions and proofs go through unchanged.

Main results:

* `seen_mul_afterFin`, `seenChanceFin_law`, `beliefAfterFin_law`, `sum_afterFin`: the finite-support
  versions of the observation and belief lemmas of `UncertainLearning.lean`;
* `lowOf_modelsLastFin`, `modelsLast_learnFin`: the finite-support version of "models last" and of
  the statement that a look leaves the lack of power unchanged on average;
* `beliefs_timeRule_fin`: **the belief rule over time** for an arbitrary model type `M` with finite
  support, where the next-situation law may depend on the model;
* `beliefs_timeRule_support`: the same theorem phrased with `(Function.support p).Finite`;
* `beliefs_timeRule_fin_univ`: with `S = univ` it is exactly `beliefs_timeRule`.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

/-! ### Laws and beliefs supported on a finite set of models -/

variable {M O : Type}

/-- **a law on a finite support**: `p` is a probability whose mass lies in the finite set `S` of
models.

* `S`: the finite set of models that carry mass
* `p`: the probability of each model

The result is the proposition `0 ≤ p`, `p = 0` outside `S` and `∑ m ∈ S, p m = 1`. -/
def IsLawOn (S : Finset M) (p : M → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ (∀ m ∉ S, p m = 0) ∧ ∑ m ∈ S, p m = 1

/-- the probability of an observation, summed over a finite support of models. -/
noncomputable def seenChanceFin (S : Finset M) (p : M → ℝ) (l : M → O → ℝ) (o : O) : ℝ :=
  ∑ m ∈ S, p m * l m o

/-- **the belief after an observation**, for a belief supported on a finite set `S` of models:
`p(m) l(m, o)` divided by the probability of the observation; all numbers are `0` if that
probability is `0`. -/
noncomputable def beliefAfterFin (S : Finset M) (p : M → ℝ) (l : M → O → ℝ) (o : O) : M → ℝ :=
  fun m => p m * l m o / seenChanceFin S p l o

/-- the probability of an observation, times a mean under the belief after it, is the part of the
mean that belongs to the observation; it holds write observations of probability `0` too. -/
theorem seen_mul_afterFin {S : Finset M} {p : M → ℝ} (hp : ∀ m ∈ S, 0 ≤ p m)
    {l : M → O → ℝ} (hl : ∀ m ∈ S, ∀ o, 0 ≤ l m o) (f : M → ℝ) (o : O) :
    seenChanceFin S p l o * ∑ m ∈ S, beliefAfterFin S p l o m * f m =
      ∑ m ∈ S, p m * l m o * f m := by
  by_cases h : seenChanceFin S p l o = 0
  · have h0 : ∀ m ∈ S, p m * l m o = 0 := fun m hm =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k hk => mul_nonneg (hp k hk) (hl k hk o)).1 h m hm
    rw [h, zero_mul]
    exact (Finset.sum_eq_zero fun m hm => by rw [h0 m hm, zero_mul]).symm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold beliefAfterFin
    field_simp

/-- the probabilities of the observations are a law. -/
theorem seenChanceFin_law [Fintype O] {S : Finset M} {p : M → ℝ} (hp : IsLawOn S p)
    {l : M → O → ℝ} (hl : ∀ m ∈ S, IsLaw (l m)) :
    IsLaw (seenChanceFin S p l) := by
  refine ⟨fun o => Finset.sum_nonneg fun m hm => mul_nonneg (hp.1 m) ((hl m hm).1 o), ?_⟩
  unfold seenChanceFin
  rw [Finset.sum_comm, ← hp.2.2]
  exact Finset.sum_congr rfl fun m hm => by
    rw [← Finset.mul_sum, (hl m hm).2, mul_one]

/-- the belief after an observation with a positive probability is a law on the same finite
support. -/
theorem beliefAfterFin_law {S : Finset M} {p : M → ℝ} (hp : IsLawOn S p)
    {l : M → O → ℝ} (hl : ∀ m ∈ S, ∀ o, 0 ≤ l m o) {o : O}
    (ho : seenChanceFin S p l o ≠ 0) : IsLawOn S (beliefAfterFin S p l o) := by
  have h0 : 0 ≤ seenChanceFin S p l o :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hp.1 m) (hl m hm o)
  refine ⟨fun m => ?_, ?_, ?_⟩
  · unfold beliefAfterFin
    by_cases hm : m ∈ S
    · exact div_nonneg (mul_nonneg (hp.1 m) (hl m hm o)) h0
    · rw [hp.2.1 m hm, zero_mul, zero_div]
  · intro m hm
    unfold beliefAfterFin
    rw [hp.2.1 m hm, zero_mul, zero_div]
  · unfold beliefAfterFin
    rw [← Finset.sum_div]
    exact div_self ho

/-- the mean of the means after the observation is the mean before, for a finite support. -/
theorem sum_afterFin [Fintype O] {S : Finset M} {p : M → ℝ} (hp : IsLawOn S p)
    {l : M → O → ℝ} (hl : ∀ m ∈ S, IsLaw (l m)) (f : M → ℝ) :
    ∑ o, seenChanceFin S p l o * ∑ m ∈ S, beliefAfterFin S p l o m * f m =
      ∑ m ∈ S, p m * f m := by
  rw [Finset.sum_congr rfl fun o _ =>
      seen_mul_afterFin (S := S) (fun m _ => hp.1 m) (fun m hm o => (hl m hm).1 o) f o, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  calc ∑ o, p m * l m o * f m = (p m * f m) * ∑ o, l m o := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
    _ = p m * f m := by rw [(hl m hm).2, mul_one]

/-! ### Models last with infinitely many models of finite support -/

variable {H : Type} [Fintype H]

/-- **everybody's power from a finitely supported belief**: `levelP` of a function `f` over the
models, with the mean taken over the finite support `S`. -/
noncomputable def levelPFin (S : Finset M) (η : ℝ) (p : M → ℝ) (f : M → ℝ) : ℝ :=
  levelL η (∑ m ∈ S, p m * lowOf η (f m))

/-- **first over the persons, then over the models**, where the belief is supported on a finite set
`S` of models. -/
noncomputable def modelsLastFin (S : Finset M) (lam ξ : ℝ) (w : H → ℝ) (p : M → ℝ)
    (I : M → H → ℝ) : ℝ :=
  levelPFin S lam p fun m => levelP ξ w (I m)

/-- the summed lack of power over a finite support is positive whenever the support has positive
total mass. -/
theorem sum_low_pos_on {η : ℝ} {S : Finset M} {p : M → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h1 : 0 < ∑ m ∈ S, p m) (f : M → ℝ) :
    0 < ∑ m ∈ S, p m * lowOf η (f m) := by
  obtain ⟨m, hm, hpos⟩ := exists_lt_of_sum_lt (s := S) (f := fun _ : M => (0 : ℝ)) (g := p)
    (by simpa using h1)
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hp m) (lowOf_pos η (f m)).le)
    ⟨m, hm, mul_pos hpos (lowOf_pos η (f m))⟩

/-- the lack of power of `levelPFin` is the mean of those over the finite support. -/
theorem lowOf_levelPFin {η : ℝ} (hη : η ≠ 0) {S : Finset M} {p : M → ℝ}
    (hp : IsLawOn S p) (f : M → ℝ) :
    lowOf η (levelPFin S η p f) = ∑ m ∈ S, p m * lowOf η (f m) := by
  have h0 : 0 < ∑ m ∈ S, p m := by rw [hp.2.2]; exact one_pos
  unfold levelPFin
  exact lowOf_levelL hη (sum_low_pos_on hp.1 h0 f)

/-- the lack of power of `modelsLastFin` is the mean of those in the models, over the finite
support. -/
theorem lowOf_modelsLastFin {lam : ℝ} (hl : lam ≠ 0) (ξ : ℝ) (w : H → ℝ) {S : Finset M}
    {p : M → ℝ} (hp : IsLawOn S p) (I : M → H → ℝ) :
    lowOf lam (modelsLastFin S lam ξ w p I) =
      ∑ m ∈ S, p m * lowOf lam (levelP ξ w (I m)) := by
  unfold modelsLastFin levelPFin
  exact lowOf_levelL hl (sum_low_pos_on hp.1 (by rw [hp.2.2]; exact one_pos) _)

/-- **a look changes nothing on average**, over infinitely many models of finite support. -/
theorem modelsLast_learnFin [Fintype O] {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) (w : H → ℝ) {S : Finset M}
    {p : M → ℝ} (hp : IsLawOn S p) {l : M → O → ℝ} (hl : ∀ m ∈ S, IsLaw (l m))
    (I : M → H → ℝ) :
    lowOf lam (modelsLastFin S lam ξ w p I) =
      ∑ o, seenChanceFin S p l o *
        lowOf lam (modelsLastFin S lam ξ w (beliefAfterFin S p l o) I) := by
  rw [lowOf_modelsLastFin hlam ξ w hp, ← sum_afterFin hp hl]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : seenChanceFin S p l o = 0
  · rw [h, zero_mul, zero_mul]
  · rw [lowOf_modelsLastFin hlam ξ w (beliefAfterFin_law hp (fun m hm o => (hl m hm).1 o) h)]

/-! ### Over time: the belief rule with infinitely many models of finite support -/

variable {S : Type} [Fintype S]

/-- **long-term power on beliefs over infinitely many models of finite support.** Let the model
type `M` be arbitrary (finite or infinite), let the belief `p` be a law on the finite set `S₀` of
models, let the discount `a` be common to all models, and let the next-situation law `T m s` and
the long-term power `L m` obey the rule in every model of the support. Then the mean of the order
`η` over the models obeys the same rule, with the belief after the next situation being
`beliefAfterFin S₀ p (fun m => T m s) s'`. -/
theorem beliefs_timeRule_fin {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ) (a : S → ℝ) {T : M → S → S → ℝ}
    {S₀ : Finset M} {p : M → ℝ} (hp : IsLawOn S₀ p) (w : H → ℝ) (I : M → S → H → ℝ)
    (L : M → S → ℝ)
    (hT : ∀ m ∈ S₀, ∀ s, IsLaw (T m s))
    (h : ∀ m ∈ S₀, TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m)) (s : S) :
    lowOf η (levelPFin S₀ η p fun m => L m s) =
      κ * (1 - a s) * lowOf η (modelsLastFin S₀ η ξ w p fun m => I m s) +
        a s * ∑ s', seenChanceFin S₀ p (fun m => T m s) s' *
          lowOf η (levelPFin S₀ η (beliefAfterFin S₀ p (fun m => T m s) s') fun m => L m s') := by
  have one : ∀ {q : M → ℝ}, IsLawOn S₀ q → 0 < ∑ m ∈ S₀, q m := fun hq => by
    rw [hq.2.2]; exact one_pos
  rw [lowOf_levelPFin hη hp, lowOf_modelsLastFin hη ξ w hp,
    Finset.sum_congr rfl fun m hm => by rw [h m hm s]]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · have e : ∀ s', seenChanceFin S₀ p (fun m => T m s) s' *
        lowOf η (levelPFin S₀ η (beliefAfterFin S₀ p (fun m => T m s) s') fun m => L m s') =
        ∑ m ∈ S₀, p m * T m s s' * lowOf η (L m s') := by
      intro s'
      by_cases h0 : seenChanceFin S₀ p (fun m => T m s) s' = 0
      · rw [← seen_mul_afterFin (S := S₀) (fun m _ => hp.1 m) (fun m hm k => (hT m hm s).1 k)
          (fun m => lowOf η (L m s')) s', h0, zero_mul, zero_mul]
      · have hq := beliefAfterFin_law hp (fun m hm k => (hT m hm s).1 k) h0
        rw [lowOf_levelPFin hη hq, seen_mul_afterFin (S := S₀) (fun m _ => hp.1 m)
          (fun m hm k => (hT m hm s).1 k) (fun m => lowOf η (L m s')) s']
    rw [Finset.sum_congr rfl fun s' _ => e s', Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring

/-! ### The form with `(Function.support p).Finite` -/

/-- a finitely supported law in the sense of `Function.support`. -/
theorem isLawOn_toFinset {p : M → ℝ} (hp0 : ∀ m, 0 ≤ p m)
    (hfin : (Function.support p).Finite) (hsum : ∑ m ∈ hfin.toFinset, p m = 1) :
    IsLawOn hfin.toFinset p :=
  ⟨hp0, fun m hm => by
    by_contra hne
    exact hm (hfin.mem_toFinset.2 hne), hsum⟩

/-- **the belief rule for a law with finite support `(Function.support p).Finite`.** -/
theorem beliefs_timeRule_support {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ) (a : S → ℝ)
    {T : M → S → S → ℝ} {w : H → ℝ} {I : M → S → H → ℝ} {L : M → S → ℝ} {p : M → ℝ}
    (hp0 : ∀ m, 0 ≤ p m) (hfin : (Function.support p).Finite)
    (hsum : ∑ m ∈ hfin.toFinset, p m = 1)
    (hT : ∀ m ∈ hfin.toFinset, ∀ s, IsLaw (T m s))
    (h : ∀ m ∈ hfin.toFinset,
      TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m)) (s : S) :
    lowOf η (levelPFin hfin.toFinset η p fun m => L m s) =
      κ * (1 - a s) * lowOf η (modelsLastFin hfin.toFinset η ξ w p fun m => I m s) +
        a s * ∑ s', seenChanceFin hfin.toFinset p (fun m => T m s) s' *
          lowOf η (levelPFin hfin.toFinset η
            (beliefAfterFin hfin.toFinset p (fun m => T m s) s') fun m => L m s') :=
  beliefs_timeRule_fin hη κ ξ a (isLawOn_toFinset hp0 hfin hsum) w I L hT h s

/-! ### Reduction to the finite case of `UncertainLearning.lean` -/

/-- a law on `univ` is a law in the sense of `IsLaw`. -/
theorem isLawOn_univ_iff {p : M → ℝ} [Fintype M] : IsLawOn Finset.univ p ↔ IsLaw p := by
  constructor
  · rintro ⟨h0, -, h1⟩
    exact ⟨h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun m hm => absurd (Finset.mem_univ m) hm, by simpa using h1⟩

/-- with the full finite type as support, `levelPFin` is `levelP`. -/
theorem levelPFin_univ {η : ℝ} (p f : M → ℝ) [Fintype M] :
    levelPFin Finset.univ η p f = levelP η p f := by
  unfold levelPFin levelP levelL lowOf
  rfl

/-- with the full finite type as support, `modelsLastFin` is `modelsLast`. -/
theorem modelsLastFin_univ {lam ξ : ℝ} (w : H → ℝ) (p : M → ℝ) (I : M → H → ℝ) [Fintype M] :
    modelsLastFin Finset.univ lam ξ w p I = modelsLast lam ξ w M p I := by
  unfold modelsLastFin modelsLast levelPFin levelP levelL lowOf
  rfl

/-- with the full finite type as support, `seenChanceFin` is `seenChance`. -/
theorem seenChanceFin_univ (p : M → ℝ) (l : M → O → ℝ) (o : O) [Fintype M] :
    seenChanceFin Finset.univ p l o = seenChance p l o := by
  unfold seenChanceFin seenChance
  rfl

/-- with the full finite type as support, `beliefAfterFin` is `beliefAfter`. -/
theorem beliefAfterFin_univ (p : M → ℝ) (l : M → O → ℝ) (o : O) [Fintype M] :
    beliefAfterFin Finset.univ p l o = beliefAfter p l o := by
  unfold beliefAfterFin beliefAfter seenChanceFin seenChance
  rfl

/-- **the finite case recovered**: taking the whole finite model type as support, the
finite-support theorem is exactly `beliefs_timeRule`. -/
theorem beliefs_timeRule_fin_univ {M : Type} [Fintype M] {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ)
    (a : S → ℝ) {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s)) (w : H → ℝ)
    (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m)) {p : M → ℝ}
    (hp : IsLaw p) (s : S) :
    lowOf η (levelP η p fun m => L m s) =
      κ * (1 - a s) * lowOf η (modelsLast η ξ w M p fun m => I m s) +
        a s * ∑ s', seenChance p (fun m => T m s) s' *
          lowOf η (levelP η (beliefAfter p (fun m => T m s) s') fun m => L m s') :=
  beliefs_timeRule_fin hη κ ξ a (isLawOn_univ_iff.mpr hp) w I L (fun m _ s => hT m s)
    (fun m _ => h m) s

/-! ### Non-vacuity on an infinite model type -/

/-- an explicit law on the infinite model type `ℕ`, supported on the two models `0` and `1`
with probability `1/2` each; the general theorem applies to it. -/
theorem isLawOn_nat_pair :
    IsLawOn ({0, 1} : Finset ℕ) (fun n : ℕ => if n = 0 then (1 / 2 : ℝ) else if n = 1 then 1 / 2 else 0) := by
  refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    have h1 : n ≠ 0 := fun h => hn (Or.inl h)
    have h2 : n ≠ 1 := fun h => hn (Or.inr h)
    dsimp only
    rw [if_neg h1, if_neg h2]
  · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    norm_num

end Uncertain

end SafeAgents

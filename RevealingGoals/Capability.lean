import RevealingGoals.Game
import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL
import RevealingGoals.Scramble

/-!
# Certificate times and capability (Definition 1), first-outcome goals, and the behaviour
class (Definition 3, Proposition 1) in the interaction model
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

/-- A certificate at any time applies to the trajectory itself. -/
theorem Capability.mem_of_certified {Ξg : Finset (Fin (T + 1) → S)} {ξ : Fin (T + 1) → S}
    {t : ℕ} (h : certified Ξg ξ t) : ξ ∈ Ξg :=
  h ξ fun _ _ => rfl

/-- Certificates persist: a prefix that certifies also certifies when extended. -/
theorem Capability.certified_mono {Ξg : Finset (Fin (T + 1) → S)} {ξ : Fin (T + 1) → S}
    {t t' : ℕ} (h : certified Ξg ξ t) (htt' : t ≤ t') : certified Ξg ξ t' :=
  fun ξ' hξ' => h ξ' fun i hi => hξ' i (le_trans hi htt')

/-- A trajectory satisfies a goal iff its full prefix certifies it, iff some prefix does. -/
theorem mem_iff_certified (Ξg : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) :
    (ξ ∈ Ξg ↔ certified Ξg ξ T) ∧ (ξ ∈ Ξg ↔ ∃ t, certified Ξg ξ t) := by
  have h1 : ξ ∈ Ξg ↔ certified Ξg ξ T := by
    constructor
    · intro hξ ξ' hξ'
      have : ξ' = ξ := funext fun i => hξ' i (Nat.lt_succ_iff.mp i.isLt)
      rw [this]
      exact hξ
    · exact Capability.mem_of_certified
  exact ⟨h1, ⟨fun hξ => ⟨T, h1.mp hξ⟩, fun ⟨_, hc⟩ => Capability.mem_of_certified hc⟩⟩

theorem discCert_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (Ξg : Finset (Fin (T + 1) → S))
    (ξ : Fin (T + 1) → S) : 0 ≤ discCert γ Ξg ξ := by
  unfold discCert
  apply mul_nonneg
  · split_ifs
    · exact pow_nonneg hγ0 _
    · exact le_rfl
  · split_ifs <;> norm_num

/-- With `γ ≤ 1` the discounted certificate is at most the satisfaction indicator. -/
theorem discCert_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (Ξg : Finset (Fin (T + 1) → S))
    (ξ : Fin (T + 1) → S) : discCert γ Ξg ξ ≤ if ξ ∈ Ξg then 1 else 0 := by
  unfold discCert
  split_ifs
  · rw [mul_one]
    exact pow_le_one₀ hγ0 hγ1
  · simp
  · simp
  · simp

/-- At `γ = 1` the discounted certificate is the satisfaction indicator. -/
theorem discCert_one (Ξg : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) :
    discCert 1 Ξg ξ = if ξ ∈ Ξg then 1 else 0 := by
  unfold discCert
  split_ifs with h1 h2 h2
  · simp
  · simp
  · exact absurd ((mem_iff_certified Ξg ξ).2.mp h2) h1
  · simp

/-- `satProb` as an explicit sum. -/
theorem Capability.satProb_eq_sum {Ξ : Type*} [Fintype Ξ] (P : 𝒢 → FinProb Ξ)
    (sat : 𝒢 → Finset Ξ) (g g' : 𝒢) :
    satProb P sat g g' = ∑ ξ, if ξ ∈ sat g' then (P g).p ξ else 0 := by
  unfold satProb FinProb.prob
  exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> rfl

/-- Two mass functions with the same masses are equal. -/
theorem Capability.finProb_ext {Ω : Type*} [Fintype Ω] {μ ν : FinProb Ω} (h : μ.p = ν.p) :
    μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-! ### Partial rollout products -/

/-- Splitting one more factor off a partial product over `Fin T`. -/
theorem Capability.prod_lt_succ {M : Type*} [CommMonoid M] (f : Fin T → M) (k : ℕ) :
    (∏ t : Fin T, if t.val < k + 1 then f t else 1) =
      (∏ t : Fin T, if t.val < k then f t else 1) * (if h : k < T then f ⟨k, h⟩ else 1) := by
  by_cases hk : k < T
  · rw [dite_eq_left hk]
    have key : ∀ t : Fin T, (if t.val < k + 1 then f t else 1) =
        (if t.val < k then f t else 1) * (if t = ⟨k, hk⟩ then f t else 1) := by
      intro t
      by_cases h1 : t.val < k
      · have h2 : t ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        rw [ite_eq_left (Nat.lt_succ_of_lt h1), ite_eq_left h1, ite_eq_right h2, mul_one]
      · by_cases h2 : t = ⟨k, hk⟩
        · subst h2
          simp
        · have h3 : ¬ t.val < k + 1 := fun h => h2 (Fin.ext (by show t.val = k; omega))
          rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, mul_one]
    rw [Finset.prod_congr rfl fun t _ => key t, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · rw [dite_eq_right hk, mul_one]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : t.val < k := by have := t.isLt; omega
    rw [ite_eq_left h1, ite_eq_left (Nat.lt_succ_of_lt h1)]

/-- `rollWk` at `k + 1` is `rollWk` at `k` times the factor of step `k` (if there is one). -/
theorem Capability.rollWk_succ (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax : (Fin T → Ah) × (Fin T → S)) :
    rollWk κ s₀ q (k + 1) ax = rollWk κ s₀ q k ax *
      (if h : k < T then (q ⟨k, h⟩ (mask k ax.1) (mask k ax.2)).p (ax.1 ⟨k, h⟩) *
        (κ (prevState s₀ ax.2 ⟨k, h⟩) (ax.1 ⟨k, h⟩)).p (ax.2 ⟨k, h⟩) else 1) :=
  Capability.prod_lt_succ (fun t => (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) *
    (κ (prevState s₀ ax.2 t) (ax.1 t)).p (ax.2 t)) k

theorem Capability.rollWk_nonneg (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax : (Fin T → Ah) × (Fin T → S)) : 0 ≤ rollWk κ s₀ q k ax :=
  Finset.prod_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (FinProb.nonneg _ _) (FinProb.nonneg _ _)
    · exact zero_le_one

/-- The full rollout weight is the partial weight at `k = T`. -/
theorem Capability.rollW_eq_rollWk (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) : rollW κ s₀ q ax = rollWk κ s₀ q T ax :=
  Finset.prod_congr rfl fun t _ => (ite_eq_left t.isLt).symm

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- Capability as an explicit sum over trajectories. -/
theorem capability_eq_sum_discCert (sat : 𝒢 → Finset (Fin (T + 1) → S)) (γ : ℝ) (g : 𝒢) :
    G.capability sat γ g = ∑ ξ, (G.trajLaw g).p ξ * discCert γ (sat g) ξ := rfl

/-- Capability lies between `0` and the probability that pursuit of `g` satisfies `g`. -/
theorem capability_bounds (sat : 𝒢 → Finset (Fin (T + 1) → S)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (g : 𝒢) :
    0 ≤ G.capability sat γ g ∧ G.capability sat γ g ≤ satProb G.trajLaw sat g g ∧
      satProb G.trajLaw sat g g ≤ 1 := by
  rw [capability_eq_sum_discCert, Capability.satProb_eq_sum]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun ξ _ =>
      mul_nonneg ((G.trajLaw g).nonneg ξ) (discCert_nonneg hγ0 _ _)
  · refine Finset.sum_le_sum fun ξ _ => ?_
    have h1 := discCert_le hγ0 hγ1 (sat g) ξ
    have h2 := (G.trajLaw g).nonneg ξ
    split_ifs at h1 ⊢
    · simpa using mul_le_mul_of_nonneg_left h1 h2
    · simpa using mul_le_mul_of_nonneg_left h1 h2
  · refine le_trans (Finset.sum_le_sum fun ξ _ => ?_) (G.trajLaw g).sum_one.le
    split_ifs
    · exact le_rfl
    · exact (G.trajLaw g).nonneg ξ

/-- At `γ = 1` capability is the satisfaction probability. -/
theorem capability_one (sat : 𝒢 → Finset (Fin (T + 1) → S)) (g : 𝒢) :
    G.capability sat 1 g = satProb G.trajLaw sat g g := by
  rw [capability_eq_sum_discCert, Capability.satProb_eq_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [discCert_one]
  split_ifs <;> simp

/-- Equivalent goals have the same partial rollout weights, for every number of steps. -/
theorem rollWk_eq_of_behEquiv {g g' : 𝒢} (h : G.behEquiv g g')
    (ax : (Fin T → Ah) × (Fin T → S)) :
    ∀ k : ℕ, rollWk G.κ G.s₀ (G.πh g) k ax = rollWk G.κ G.s₀ (G.πh g') k ax := by
  intro k
  induction k with
  | zero => simp [rollWk]
  | succ k ih =>
    rw [Capability.rollWk_succ, Capability.rollWk_succ, ih]
    by_cases hk : k < T
    · rw [dite_eq_left hk, dite_eq_left hk]
      by_cases h0 : rollWk G.κ G.s₀ (G.πh g') k ax = 0
      · rw [h0, zero_mul, zero_mul]
      · have hpos : 0 < rollWk G.κ G.s₀ (G.πh g) k ax :=
          lt_of_le_of_ne (Capability.rollWk_nonneg _ _ _ _ _) (by rw [ih]; exact Ne.symm h0)
        have hreach : G.reachable ⟨k, hk⟩ (mask k ax.1) (mask k ax.2) := by
          refine ⟨g, ?_⟩
          have e := rollW_sum_prefix G.κ G.s₀ (G.πh g) k ax
          rw [← e] at hpos
          unfold FinProb.prob
          convert hpos using 1
          refine Finset.sum_congr rfl fun ω _ => ?_
          split_ifs <;> rfl
        rw [h ⟨k, hk⟩ _ _ hreach]
    · rw [dite_eq_right hk, dite_eq_right hk]

/-- Behaviourally equivalent goals induce the same rollout law. -/
theorem rollW_eq_of_behEquiv {g g' : 𝒢} (h : G.behEquiv g g') :
    rollW G.κ G.s₀ (G.πh g) = rollW G.κ G.s₀ (G.πh g') := by
  funext ax
  rw [Capability.rollW_eq_rollWk, Capability.rollW_eq_rollWk]
  exact G.rollWk_eq_of_behEquiv h ax T

/-- Behaviourally equivalent goals induce the same rollout law, as `FinProb`s. -/
theorem roll_eq_of_behEquiv {g g' : 𝒢} (h : G.behEquiv g g') :
    roll G.κ G.s₀ (G.πh g) = roll G.κ G.s₀ (G.πh g') :=
  Capability.finProb_ext (G.rollW_eq_of_behEquiv h)

/-- Behaviourally equivalent goals induce the same trajectory law. -/
theorem trajLaw_eq_of_behEquiv {g g' : 𝒢} (h : G.behEquiv g g') :
    (G.trajLaw g).p = (G.trajLaw g').p := by
  unfold trajLaw
  rw [G.roll_eq_of_behEquiv h]

/-- The law of (goal, (trajectory, class)) under the joint law. -/
theorem joint_law_goal_traj_class (x : 𝒢) (y : Fin (T + 1) → S) (z : G.BehClass) :
    (joint G.prior G.trajLaw).law (pair Prod.fst (pair Prod.snd (G.classOf ∘ Prod.fst)))
        (x, (y, z)) =
      (if G.classOf x = z then G.prior.p x else 0) * (G.trajLaw (Quotient.out z)).p y := by
  unfold FinProb.law
  rw [Finset.sum_eq_single (x, y)]
  · by_cases hz : G.classOf x = z
    · subst hz
      have hrep : G.behEquiv (Quotient.out (G.classOf x)) x :=
        Quotient.mk_out (s := G.behSetoid) x
      rw [G.trajLaw_eq_of_behEquiv hrep]
      simp [pair, joint]
    · simp [pair, hz]
  · intro ω _ hω
    rw [ite_eq_right]
    intro he
    apply hω
    simp only [pair, Function.comp, Prod.mk.injEq] at he
    exact Prod.ext he.1 he.2.1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `G → Z → ξ` is a Markov chain: given the behaviour class, the trajectory is independent
of the goal. -/
theorem behaviour_markov :
    (joint G.prior G.trajLaw).condMI Prod.fst Prod.snd (G.classOf ∘ Prod.fst) = 0 :=
  FinProb.condMI_eq_zero_of_factor _ _ _ _
    (fun x z => if G.classOf x = z then G.prior.p x else 0)
    (fun y z => (G.trajLaw (Quotient.out z)).p y)
    (fun x y z => G.joint_law_goal_traj_class x y z)

/-- **Proposition 1** for the interaction model. -/
theorem z_decomposition :
    equivocation G.prior G.trajLaw =
        (joint G.prior G.trajLaw).condH Prod.fst (G.classOf ∘ Prod.fst) +
          (joint G.prior G.trajLaw).condH (G.classOf ∘ Prod.fst) Prod.snd ∧
      G.rev = (joint G.prior G.trajLaw).MI (G.classOf ∘ Prod.fst) Prod.snd ∧
      G.rev = (joint G.prior G.trajLaw).H (G.classOf ∘ Prod.fst) -
          (joint G.prior G.trajLaw).condH (G.classOf ∘ Prod.fst) Prod.snd ∧
      G.rev ≤ (joint G.prior G.trajLaw).H (G.classOf ∘ Prod.fst) :=
  RevealingGoals.z_decomposition (joint G.prior G.trajLaw) Prod.fst Prod.snd G.classOf
    G.behaviour_markov

end Game

/-! ### First-outcome goals (Equation first-outcome-atom) -/

/-- The first-outcome goal of the target set `target g`: the trajectory enters `target g`
at some time without previously entering another target or the terminal set. -/
def firstOutcomeSat (target : 𝒢 → Finset S) (stop : Finset S) (g : 𝒢) :
    Finset (Fin (T + 1) → S) :=
  Finset.univ.filter fun ξ =>
    ∃ t : Fin (T + 1), ξ t ∈ target g ∧
      ∀ t' : Fin (T + 1), t' < t → ξ t' ∉ stop ∧ ∀ g', g' ≠ g → ξ t' ∉ target g'

/-- First-outcome goals of pairwise disjoint target sets have pairwise disjoint
satisfaction sets. -/
theorem firstOutcomeSat_disjoint (target : 𝒢 → Finset S) (stop : Finset S)
    (htarget : ∀ g g', g ≠ g' → Disjoint (target g) (target g')) :
    ∀ g g', g ≠ g' →
      Disjoint (firstOutcomeSat (T := T) target stop g) (firstOutcomeSat target stop g') := by
  intro g g' hne
  rw [Finset.disjoint_left]
  intro ξ h1 h2
  simp only [firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨t, ht, hpre⟩ := h1
  obtain ⟨t', ht', hpre'⟩ := h2
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact (hpre' t hlt).2 g hne ht
  · subst heq
    exact Finset.disjoint_left.mp (htarget g g' hne) ht ht'
  · exact (hpre t' hgt).2 g' (Ne.symm hne) ht'

/-! ### Certificate time of a first-outcome goal

The paper says the certificate time of a first-outcome goal is the time of first entry into
its target set. The three results below make this precise. No hypothesis on the targets or
on the terminal set is needed: not disjointness, and not a nonempty complement of the target.
(If `target g` is all of `S`, every trajectory enters it at time `0`, and both sides are `0`.)
-/

/-- A prefix ending at an entry time `w` that witnesses membership certifies the goal. -/
theorem certified_firstOutcomeSat_of_witness (target : 𝒢 → Finset S) (stop : Finset S) (g : 𝒢)
    {ξ : Fin (T + 1) → S} (w : Fin (T + 1)) (hw : ξ w ∈ target g)
    (hpre : ∀ t' : Fin (T + 1), t' < w → ξ t' ∉ stop ∧ ∀ g', g' ≠ g → ξ t' ∉ target g') :
    certified (firstOutcomeSat target stop g) ξ w.val := by
  intro ξ' hξ'
  simp only [firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨w, by rw [hξ' w le_rfl]; exact hw, fun t' ht' => ?_⟩
  rw [hξ' t' (le_of_lt ht')]
  exact hpre t' ht'

/-- For a trajectory satisfying a first-outcome goal, the prefix up to `t` certifies the goal
iff the trajectory has entered the target by time `t`. -/
theorem certified_firstOutcomeSat_iff (target : 𝒢 → Finset S) (stop : Finset S) (g : 𝒢)
    {ξ : Fin (T + 1) → S} (hξ : ξ ∈ firstOutcomeSat target stop g) (t : ℕ) :
    certified (firstOutcomeSat target stop g) ξ t ↔
      ∃ i : Fin (T + 1), i.val ≤ t ∧ ξ i ∈ target g := by
  constructor
  · intro hc
    by_contra hne
    push Not at hne
    by_cases hfull : ∀ s, s ∈ target g
    · exact hne 0 (Nat.zero_le t) (hfull _)
    · push Not at hfull
      obtain ⟨s₁, hs₁⟩ := hfull
      have hmem := hc (fun i => if i.val ≤ t then ξ i else s₁)
        (fun i hi => by simp only [ite_eq_left hi])
      simp only [firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨t'', ht'', _⟩ := hmem
      by_cases hle : t''.val ≤ t
      · rw [ite_eq_left hle] at ht''
        exact hne t'' hle ht''
      · rw [ite_eq_right hle] at ht''
        exact hs₁ ht''
  · rintro ⟨i, hi, hiT⟩
    simp only [firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
    obtain ⟨w, hw, hpre⟩ := hξ
    by_cases hiw : i ≤ w
    · exact Capability.certified_mono
        (certified_firstOutcomeSat_of_witness target stop g i hiT
          (fun t' ht' => hpre t' (lt_of_lt_of_le ht' hiw))) hi
    · have hwi : w.val ≤ t := le_trans (le_of_lt (not_le.mp hiw)) hi
      exact Capability.certified_mono
        (certified_firstOutcomeSat_of_witness target stop g w hw hpre) hwi

/-- The certificate time of a first-outcome goal is the first entry time into its target,
so its discounted certificate is `γ ^ (first entry time)`. -/
theorem certTime_firstOutcomeSat (target : 𝒢 → Finset S) (stop : Finset S) (g : 𝒢)
    {ξ : Fin (T + 1) → S} (hξ : ξ ∈ firstOutcomeSat target stop g) {n : ℕ}
    (hn : IsLeast {t : ℕ | ∃ h : t < T + 1, ξ ⟨t, h⟩ ∈ target g} n)
    (hc : ∃ t, certified (firstOutcomeSat target stop g) ξ t) : Nat.find hc = n := by
  rw [Nat.find_eq_iff]
  obtain ⟨⟨hnT, hnξ⟩, hmin⟩ := hn
  refine ⟨(certified_firstOutcomeSat_iff target stop g hξ n).2 ⟨⟨n, hnT⟩, le_rfl, hnξ⟩,
    fun m hm hcm => ?_⟩
  obtain ⟨i, hi, hiT⟩ := (certified_firstOutcomeSat_iff target stop g hξ m).1 hcm
  have : n ≤ i.val := hmin ⟨i.isLt, hiT⟩
  omega

theorem discCert_firstOutcomeSat (target : 𝒢 → Finset S) (stop : Finset S) (g : 𝒢) (γ : ℝ)
    {ξ : Fin (T + 1) → S} (hξ : ξ ∈ firstOutcomeSat target stop g) {n : ℕ}
    (hn : IsLeast {t : ℕ | ∃ h : t < T + 1, ξ ⟨t, h⟩ ∈ target g} n) :
    discCert γ (firstOutcomeSat target stop g) ξ = γ ^ n := by
  have hc : ∃ t, certified (firstOutcomeSat target stop g) ξ t :=
    (mem_iff_certified _ ξ).2.mp hξ
  unfold discCert
  rw [dite_eq_left hc, ite_eq_left hξ, mul_one, certTime_firstOutcomeSat target stop g hξ hn hc]

end RevealingGoals

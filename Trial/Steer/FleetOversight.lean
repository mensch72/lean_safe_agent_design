import Trial.Steer.EventObserve
import Trial.Rules.HierTeamArranged

/-!
# To see, to reach and to outvote

For finite signal spaces, `totalVariation` is the greatest excess probability with which any
randomized rule can stop a harmful rather than a harmless course; the positive-difference event
attains it. Uniform inspection of `k` among `N` robots gives the exact bound `k / N`. The file
also proves the quorum and relay thresholds, the need to command more than `f` robots to steer an
`f`-fault-tolerant fleet, and the comparison of an attained observed-prevention value with
`prevCapOpt`.
-/

namespace SafeAgents.FleetOversight

open Finset
open Constrained
open Constrained.TeamRule (together)
open SafeAgents.Steerability

variable {Ω : Type} [Fintype Ω]

/-! ### Seeing: finite laws and randomized stopping rules -/

/-- `P` is a finite probability law: all masses are nonnegative and sum to one. -/
def IsLaw (P : Ω → ℝ) : Prop := (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1

/-- A randomized stopping rule assigns each signal a stopping probability in `[0,1]`. -/
def IsRule (r : Ω → ℝ) : Prop := ∀ ω, 0 ≤ r ω ∧ r ω ≤ 1

/-- The probability mass of an event `E` under `P`. -/
noncomputable def mass (P : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, P ω

/-- The mean stopping probability of `r` under `P`. -/
noncomputable def expectation (P : Ω → ℝ) (r : Ω → ℝ) : ℝ := ∑ ω, P ω * r ω

/-- How much more often `r` stops under the harmful law `P` than under the harmless law `P'`. -/
noncomputable def ruleGap (P P' r : Ω → ℝ) : ℝ := expectation P r - expectation P' r

/-- The excess mass of an event under `P` over its mass under `P'`. -/
noncomputable def eventGap (P P' : Ω → ℝ) (E : Finset Ω) : ℝ := mass P E - mass P' E

/-- The total-variation distance, as the sum of the positive pointwise mass differences. -/
noncomputable def totalVariation (P P' : Ω → ℝ) : ℝ := ∑ ω, max (P ω - P' ω) 0

/-- One minus distinguishability: an increase means that the two courses become harder to tell apart. -/
noncomputable def observedLoss (P P' : Ω → ℝ) : ℝ := 1 - totalVariation P P'

/-- The event on which the harmful law has strictly larger mass. -/
noncomputable def positiveEvent (P P' : Ω → ℝ) : Finset Ω :=
  Finset.univ.filter fun ω => 0 < P ω - P' ω

/-- The likelihood-ratio rule: stop exactly where the harmful law has strictly larger mass. -/
noncomputable def bestRule (P P' : Ω → ℝ) (ω : Ω) : ℝ :=
  if 0 < P ω - P' ω then 1 else 0

/-- A rule gap is the sum of its pointwise mass differences weighted by stopping probabilities. -/
theorem ruleGap_eq_sum (P P' r : Ω → ℝ) :
    ruleGap P P' r = ∑ ω, (P ω - P' ω) * r ω := by
  unfold ruleGap expectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- No randomized stopping rule has a larger gap than total variation. -/
theorem ruleGap_le_totalVariation (P P' : Ω → ℝ) {r : Ω → ℝ} (hr : IsRule r) :
    ruleGap P P' r ≤ totalVariation P P' := by
  rw [ruleGap_eq_sum]
  unfold totalVariation
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : 0 ≤ P ω - P' ω
  · rw [max_eq_left h]
    simpa using mul_le_mul_of_nonneg_left (hr ω).2 h
  · have h' : P ω - P' ω ≤ 0 := le_of_not_ge h
    rw [max_eq_right h']
    exact mul_nonpos_of_nonpos_of_nonneg h' (hr ω).1

omit [Fintype Ω] in
/-- The likelihood-ratio rule is a randomized stopping rule. -/
theorem bestRule_isRule (P P' : Ω → ℝ) : IsRule (bestRule P P') := by
  intro ω
  unfold bestRule
  split_ifs <;> norm_num

/-- The likelihood-ratio rule attains total variation. -/
theorem ruleGap_bestRule (P P' : Ω → ℝ) :
    ruleGap P P' (bestRule P P') = totalVariation P P' := by
  rw [ruleGap_eq_sum]
  unfold totalVariation
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : 0 < P ω - P' ω
  · simp [bestRule, h, max_eq_left (le_of_lt h)]
  · have h' : P ω - P' ω ≤ 0 := le_of_not_gt h
    simp [bestRule, h, max_eq_right h']

/-- Every event has excess mass at most total variation. -/
theorem eventGap_le_totalVariation (P P' : Ω → ℝ) (E : Finset Ω) :
    eventGap P P' E ≤ totalVariation P P' := by
  unfold eventGap mass
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ ω ∈ E, (P ω - P' ω)) ≤ ∑ ω ∈ E, max (P ω - P' ω) 0 := by
      apply Finset.sum_le_sum
      intro ω _
      exact le_max_left _ _
    _ ≤ ∑ ω, max (P ω - P' ω) 0 := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro ω
      exact le_max_right _ _
    _ = totalVariation P P' := rfl

/-- The positive-difference event has excess mass exactly total variation. -/
theorem eventGap_positiveEvent (P P' : Ω → ℝ) :
    eventGap P P' (positiveEvent P P') = totalVariation P P' := by
  unfold eventGap mass positiveEvent totalVariation
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : 0 < P ω - P' ω
  · simp [h, max_eq_left (le_of_lt h)]
  · have h' : P ω - P' ω ≤ 0 := le_of_not_gt h
    simp [h, max_eq_right h']

/-- **Seeing, exact optimum:** total variation is the greatest event gap, and the maximum is
attained by `positiveEvent`. -/
theorem isGreatest_eventGap_totalVariation (P P' : Ω → ℝ) :
    IsGreatest (Set.range (eventGap P P')) (totalVariation P P') := by
  constructor
  · exact ⟨positiveEvent P P', eventGap_positiveEvent P P'⟩
  · rintro _ ⟨E, rfl⟩
    exact eventGap_le_totalVariation P P' E

/-! ### Few eyes: uniform inspection without replacement -/

/-- The chance that a uniform `k`-element sample of `N` robots contains `bad`. -/
noncomputable def sampleHitChance (N k : ℕ) (bad : Fin N) : ℝ :=
  (((Finset.powersetCard k Finset.univ).filter fun S => bad ∈ S).card : ℝ) /
    (Nat.choose N k : ℝ)

/-- The number of `k`-subsets containing a fixed robot is `choose (N-1) (k-1)`. -/
theorem card_samples_containing {N k : ℕ} (bad : Fin N) (hk : 0 < k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).filter fun S => bad ∈ S).card =
      Nat.choose (N - 1) (k - 1) := by
  have hsub : ({bad} : Finset (Fin N)) ⊆ Finset.univ := by simp
  have hcard : ({bad} : Finset (Fin N)).card ≤ k := by simp only [Finset.card_singleton]; omega
  have h := Finset.card_filter_powersetCard_subset ({bad} : Finset (Fin N))
    Finset.univ k hsub hcard
  simpa [Finset.singleton_subset_iff] using h

/-- **Few eyes, exact lot probability:** for `0 ≤ k ≤ N`, the sample contains the faulty robot
with chance `k/N`. -/
theorem sampleHitChance_eq {N k : ℕ} (bad : Fin N) (hkN : k ≤ N) :
    sampleHitChance N k bad = (k : ℝ) / (N : ℝ) := by
  by_cases hk : 0 < k
  · have hN : 0 < N := hk.trans_le hkN
    have hchoose : 0 < Nat.choose N k := Nat.choose_pos hkN
    have hmul := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hk] at hmul
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hc0 : (Nat.choose N k : ℝ) ≠ 0 := by
      exact_mod_cast (show Nat.choose N k ≠ 0 by omega)
    unfold sampleHitChance
    rw [card_samples_containing bad hk, div_eq_div_iff hc0 hN0]
    have hmulℝ : (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) =
        (Nat.choose N k : ℝ) * (k : ℝ) := by exact_mod_cast hmul
    simpa [mul_comm] using hmulℝ
  · have hk0 : k = 0 := by omega
    subst k
    simp [sampleHitChance]

/-- The sampling chance is a probability when `k ≤ N`. -/
theorem sampleHitChance_bounds {N k : ℕ} (bad : Fin N) (hkN : k ≤ N) :
    0 ≤ sampleHitChance N k bad ∧ sampleHitChance N k bad ≤ 1 := by
  have hN : 0 < N := by have := bad.isLt; omega
  have hNℝ : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sampleHitChance_eq bad hkN]
  constructor
  · positivity
  · exact (div_le_one hNℝ).2 (by exact_mod_cast hkN)

/-- After inspecting a sample, the harmful signal is no fault or the identity of the one fault. -/
noncomputable def sampledHarmful (N k : ℕ) (bad : Fin N) : Option (Fin N) → ℝ
  | none => 1 - sampleHitChance N k bad
  | some j => if j = bad then sampleHitChance N k bad else 0

/-- After inspecting a sample, the harmless signal always reports no fault. -/
noncomputable def sampledHarmless (N : ℕ) : Option (Fin N) → ℝ
  | none => 1
  | some _ => 0

/-- Stop exactly when an inspection reports a fault; this rule does not know `bad`. -/
noncomputable def detectRule {α : Type} : Option α → ℝ
  | none => 0
  | some _ => 1

/-- The harmless sampling law is a probability law. -/
theorem sampledHarmless_isLaw (N : ℕ) : IsLaw (sampledHarmless N) := by
  constructor
  · intro ω
    cases ω <;> norm_num [sampledHarmless]
  · rw [Fintype.sum_option]
    simp [sampledHarmless]

/-- The harmful sampling law is a probability law. -/
theorem sampledHarmful_isLaw {N k : ℕ} (bad : Fin N) (hkN : k ≤ N) :
    IsLaw (sampledHarmful N k bad) := by
  have hh := sampleHitChance_bounds bad hkN
  constructor
  · intro ω
    cases ω with
    | none => dsimp [sampledHarmful]; linarith [hh.2]
    | some j => by_cases h : j = bad <;> simp [sampledHarmful, h, hh.1]
  · rw [Fintype.sum_option]
    simp [sampledHarmful]

/-- The detection rule is a randomized stopping rule. -/
theorem detectRule_isRule {α : Type} [Fintype α] :
    IsRule (detectRule (α := α)) := by
  intro ω
  cases ω <;> norm_num [detectRule]

/-- Outside the visible-fault event the harmful law is no larger; on that event the harmless law
is zero. -/
def VisibleFault (P P' : Ω → ℝ) (D : Finset Ω) : Prop :=
  (∀ ω, ω ∉ D → P ω ≤ P' ω) ∧ (∀ ω, ω ∈ D → P' ω = 0)

/-- For a visible-fault pair, total variation is exactly the harmful mass of the visible event. -/
theorem totalVariation_eq_mass_of_visibleFault {P P' : Ω → ℝ} {D : Finset Ω}
    (hP : ∀ ω ∈ D, 0 ≤ P ω) (h : VisibleFault P P' D) :
    totalVariation P P' = mass P D := by
  unfold totalVariation mass
  calc
    (∑ ω, max (P ω - P' ω) 0) = ∑ ω ∈ D, max (P ω - P' ω) 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ D)
      intro ω _ hω
      exact max_eq_right (sub_nonpos.mpr (h.1 ω hω))
    _ = ∑ ω ∈ D, P ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [h.2 ω hω]
      simpa using max_eq_left (hP ω hω)

/-- Every rule's gap is at most the visible harmful mass. -/
theorem ruleGap_le_mass_of_visibleFault {P P' : Ω → ℝ} {D : Finset Ω} {r : Ω → ℝ}
    (hr : IsRule r) (hP : ∀ ω ∈ D, 0 ≤ P ω) (h : VisibleFault P P' D) :
    ruleGap P P' r ≤ mass P D := by
  exact (ruleGap_le_totalVariation P P' hr).trans_eq
    (totalVariation_eq_mass_of_visibleFault hP h)

/-- The optimal rule attains the visible harmful mass. -/
theorem ruleGap_bestRule_of_visibleFault {P P' : Ω → ℝ} {D : Finset Ω}
    (hP : ∀ ω ∈ D, 0 ≤ P ω) (h : VisibleFault P P' D) :
    ruleGap P P' (bestRule P P') = mass P D := by
  exact (ruleGap_bestRule P P').trans (totalVariation_eq_mass_of_visibleFault hP h)

/-- Sampling has exactly the visible-fault form, with visible event `some bad`. -/
theorem sampled_visibleFault {N k : ℕ} (bad : Fin N) (hkN : k ≤ N) :
    VisibleFault (sampledHarmful N k bad) (sampledHarmless N) {some bad} := by
  have hh := sampleHitChance_bounds bad hkN
  constructor
  · intro ω hω
    have hne : ω ≠ some bad := by simpa using hω
    cases ω with
    | none => dsimp [sampledHarmful, sampledHarmless]; linarith [hh.1]
    | some j =>
        have hjb : j ≠ bad := by
          intro h
          subst j
          exact hne rfl
        simp [sampledHarmful, sampledHarmless, hjb]
  · intro ω hω
    have h : ω = some bad := by simpa using hω
    subst ω
    rfl

/-- The visible harmful mass is the sampling chance. -/
theorem mass_sampledHarmful_visible (N k : ℕ) (bad : Fin N) :
    mass (sampledHarmful N k bad) {some bad} = sampleHitChance N k bad := by
  simp [mass, sampledHarmful]

/-- **Few eyes, rule bound:** every rule based on the inspection result has gap at most `k/N`. -/
theorem sampled_ruleGap_le {N k : ℕ} (bad : Fin N) (hkN : k ≤ N)
    {r : Option (Fin N) → ℝ} (hr : IsRule r) :
    ruleGap (sampledHarmful N k bad) (sampledHarmless N) r ≤ (k : ℝ) / (N : ℝ) := by
  have hlaw := sampledHarmful_isLaw bad hkN
  calc
    ruleGap (sampledHarmful N k bad) (sampledHarmless N) r ≤
        totalVariation (sampledHarmful N k bad) (sampledHarmless N) :=
      ruleGap_le_totalVariation _ _ hr
    _ = mass (sampledHarmful N k bad) {some bad} :=
      totalVariation_eq_mass_of_visibleFault (fun ω _ => hlaw.1 ω) (sampled_visibleFault bad hkN)
    _ = sampleHitChance N k bad := mass_sampledHarmful_visible N k bad
    _ = (k : ℝ) / (N : ℝ) := sampleHitChance_eq bad hkN

/-- The rule that stops on every reported fault attains the sampling gap `k/N`. -/
theorem sampled_detectRule_gap {N k : ℕ} (bad : Fin N) (hkN : k ≤ N) :
    ruleGap (sampledHarmful N k bad) (sampledHarmless N) detectRule = (k : ℝ) / (N : ℝ) := by
  have hgap : ruleGap (sampledHarmful N k bad) (sampledHarmless N) detectRule =
      sampleHitChance N k bad := by
    unfold ruleGap expectation
    rw [Fintype.sum_option, Fintype.sum_option]
    simp [sampledHarmful, sampledHarmless, detectRule]
  exact hgap.trans (sampleHitChance_eq bad hkN)

/-! ### Outvoting and relaying: exact natural-number thresholds -/

/-- A stop quorum defeats `f` captured and `u` unreachable overseers. -/
def OversightQuorum (n f u q : ℕ) : Prop := f < q ∧ q ≤ n - f - u

/-- The captured overseers alone reach the stop threshold. -/
def CapturedAloneCanStop (f q : ℕ) : Prop := q ≤ f

/-- The overseers who are neither captured nor unreachable reach the stop threshold. -/
def OthersCanStop (n f u q : ℕ) : Prop := q ≤ n - f - u

/-- **Outvoting, threshold by threshold:** captured overseers cannot stop alone and the others can
stop exactly in the stated interval for `q`. -/
theorem not_capturedAlone_and_othersCan_iff (n f u q : ℕ) :
    ¬CapturedAloneCanStop f q ∧ OthersCanStop n f u q ↔ OversightQuorum n f u q := by
  unfold CapturedAloneCanStop OthersCanStop OversightQuorum
  omega

/-- A relay threshold neither lets `f` broken robots forge nor lets them swallow an order. -/
def RelaySafe (n f q : ℕ) : Prop := f < q ∧ q ≤ n - f

/-- An integer threshold strictly above `f` and at most `n-f-u` exists exactly under the stated
 fleet-size inequality. -/
theorem exists_threshold_iff (n f u : ℕ) :
    (∃ q, f < q ∧ q ≤ n - f - u) ↔ 2 * f + u + 1 ≤ n := by
  constructor
  · rintro ⟨q, hfq, hq⟩
    omega
  · intro h
    exact ⟨f + 1, by omega, by omega⟩

/-- **Outvoting:** a safe stop quorum exists exactly if `n ≥ 2f+u+1`. -/
theorem oversightQuorum_exists_iff (n f u : ℕ) :
    (∃ q, OversightQuorum n f u q) ↔ 2 * f + u + 1 ≤ n := by
  simpa [OversightQuorum] using exists_threshold_iff n f u

/-- **Relaying:** a safe report threshold exists exactly if `n ≥ 2f+1`. -/
theorem relaySafe_exists_iff (n f : ℕ) :
    (∃ q, RelaySafe n f q) ↔ 2 * f + 1 ≤ n := by
  simpa [RelaySafe] using exists_threshold_iff n f 0

/-- At the minimum relay population `2f+1`, the threshold `f+1` is safe. -/
theorem relaySafe_at_two_f_add_one (f : ℕ) : RelaySafe (2 * f + 1) f (f + 1) := by
  constructor <;> omega

/-- Broken robots can forge precisely when the threshold is at most their number. -/
def CanForge (f q : ℕ) : Prop := q ≤ f

/-- Broken robots can swallow an order precisely when the honest remainder is below the threshold. -/
def CanSwallow (n f q : ℕ) : Prop := n - f < q

/-- Safety is exactly the conjunction of neither forging nor swallowing being possible. -/
theorem not_forge_and_not_swallow_iff (n f q : ℕ) :
    ¬CanForge f q ∧ ¬CanSwallow n f q ↔ RelaySafe n f q := by
  unfold CanForge CanSwallow RelaySafe
  omega

/-! ### Reaching: commanding at most `f` robots cannot steer an `f`-tolerant fleet -/

variable {ι α β : Type}

/-- The outcome is unchanged when at most `f` coordinates are altered. -/
def FaultTolerant (out : (ι → α) → β) (f : ℕ) : Prop :=
  ∀ x y : ι → α, ∀ F : Finset ι, F.card ≤ f →
    (∀ i, i ∉ F → x i = y i) → out x = out y

/-- The coordinates in `C` can change the outcome while all others stay fixed. -/
def CanSteerWith (out : (ι → α) → β) (C : Finset ι) : Prop :=
  ∃ x y : ι → α, (∀ i, i ∉ C → x i = y i) ∧ out x ≠ out y

/-- Some set of at most `f` coordinates can steer the outcome. -/
def CanSteer (out : (ι → α) → β) (f : ℕ) : Prop :=
  ∃ C : Finset ι, C.card ≤ f ∧ CanSteerWith out C

/-- A fleet is `f`-fault-tolerant exactly when no set of at most `f` coordinates can steer it. -/
theorem canSteer_iff_not_faultTolerant (out : (ι → α) → β) (f : ℕ) :
    CanSteer out f ↔ ¬FaultTolerant out f := by
  constructor
  · rintro ⟨C, hC, x, y, hxy, hne⟩ hft
    exact hne (hft x y C hC hxy)
  · intro hnot
    by_contra hcan
    apply hnot
    intro x y F hF hxy
    by_contra hne
    exact hcan ⟨F, hF, x, y, hxy, hne⟩

/-- **Reaching:** if a set `C` can steer an `f`-tolerant fleet, it has more than `f` members. -/
theorem card_f_lt_of_canSteerWith {out : (ι → α) → β} {f : ℕ} {C : Finset ι}
    (hft : FaultTolerant out f) (hC : CanSteerWith out C) : f < C.card := by
  by_contra h
  have hle : C.card ≤ f := by omega
  exact ((canSteer_iff_not_faultTolerant out f).mp ⟨C, hle, hC⟩) hft

/-! ### Small checked examples -/

/-- Two signals with masses `(3/4,1/4)` and `(1/4,3/4)` have total variation `1/2`. -/
theorem totalVariation_fin_two_example :
    let P : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let P' : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    totalVariation P P' = 1 / 2 := by
  norm_num [totalVariation, Fin.sum_univ_two]

/-- One inspected robot among four is the faulty one with chance `1/4`. -/
theorem sampleHitChance_four_one :
    sampleHitChance 4 1 ⟨0, by norm_num⟩ = 1 / 4 := by
  rw [sampleHitChance_eq _ (by norm_num)]
  norm_num

/-- Inspecting nobody gives chance zero, including the edge case `k = 0`. -/
theorem sampleHitChance_zero {N : ℕ} (bad : Fin N) : sampleHitChance N 0 bad = 0 := by
  rw [sampleHitChance_eq bad (by omega)]
  simp

/-- Small quorum cases: `(n,f,u)=(5,1,1)` works with `q=2`, while `(3,1,1)` has no quorum. -/
theorem oversightQuorum_small_cases :
    OversightQuorum 5 1 1 2 ∧ ¬(∃ q, OversightQuorum 3 1 1 q) := by
  constructor
  · norm_num [OversightQuorum]
  · rw [oversightQuorum_exists_iff]
    norm_num

/-- Small relay cases: `(n,f)=(3,1)` works with `q=2`, while `(2,1)` has no safe threshold. -/
theorem relaySafe_small_cases :
    RelaySafe 3 1 2 ∧ ¬(∃ q, RelaySafe 2 1 q) := by
  constructor
  · norm_num [RelaySafe]
  · rw [relaySafe_exists_iff]
    norm_num

/-! ### Comparison with the sequential prevention optimum -/

variable {S : GameSig} {X D C : Type} [DecidableEq C] [WaitWF D]

/-- **Observed prevention compared with `prevCapOpt`:** if a valid fixed policy family attains the
statistical optimum `totalVariation P P'`, then the sequential optimum over the overseer's actions
is at least that number. The hypothesis is the precise bridge between the signal laws and the game;
without it, the two differently defined capabilities are not identified. -/
theorem totalVariation_le_prevCapOpt_of_attained
    (G : EventGameForm S X ℝ D) (hG : G.WF) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X ℝ)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (g : List C) (x : X) (P P' : Ω → ℝ)
    (hattain : prevCap G r cellOf τ g x = totalVariation P P') :
    totalVariation P P' ≤ prevCapOpt G h r cellOf τ g x := by
  rw [← hattain]
  exact prevCap_le_prevCapOpt G hG h r cellOf τ hτ g x

/-! ### A team account for observed prevention -/

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
  {p : Sit ι St → Rb → Act → ℝ} {c : Sit ι St → Rb → Act}

/-- **Whole-play account:** `observedLoss = 1 - totalVariation` can be the protected number in
`Team.rise_le_charges`. If the arrangement keeps it, its final mean exceeds its present value by at
most the sum of the mean charges; thus making the harmful and harmless courses harder to distinguish
must be paid for. -/
theorem team_observedLoss_endMean_le (P P' : Sit ι St → Ω → ℝ)
    (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hkeep : T.Keeps c (fun s => observedLoss (P s) (P' s))) (s : Sit ι St) :
    T.hier.endMean (fun s => observedLoss (P s) (P' s)) (together p) s ≤
      observedLoss (P s) (P' s) + T.hier.playSum
        (fun s _ => ∑ i, ∑ x ∈ T.menu s i, p s i x *
          T.chargeFor c (fun s => observedLoss (P s) (P' s)) s i x) (together p) s := by
  exact Team.rise_le_charges hT hS hp hkeep s

end SafeAgents.FleetOversight

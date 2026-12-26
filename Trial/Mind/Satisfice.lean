import Trial.Mind.SatisficeLength
import Trial.Aspiration.RuleGuarantee

/-!
# Trial: satisficing active inference, 2: the guarantee (plan Section 5.11, "A bridge between the
two"; task 9.3)

`r` is the free mover, the others play σ.  A behaviour with memory is a map `pol` from the histories
to state policies; its classical expected free energy `histEFE` is `classicalEFE` on the form whose
states carry the history.  The metrics are `f_{τ,o}` and `h` (`efeCm`), their feasibility sets those
of the set-valued recursion (`efeSpec`), the vector of totals of a behaviour is `histTotals`.

* `histEFE_eq`: `histEFE` is the convex function `efeOf` of `histTotals`.
* `exists_histTotals_mem`: an aspiration set that meets the feasibility set at the start contains
  the vector of totals of a behaviour with memory (`guarantee`).
* `exists_histEFE_le_iff`: **satisficing**: some behaviour with memory has `G ≤ G₀` exactly if the
  convex set `{G ≤ G₀}` meets the feasibility set at the start.
* `exists_histEFE_eq`: **between two attained values every value is attained**.
* `satisficing_convex`: the vectors of totals of the satisficing behaviours form a convex set.
* `histTotals_isProb`: with a fixed length (every play has at least `T` moves of `r`) the totals at
  every step are a probability.  No other theorem here has a hypothesis on the length, and none one
  on the dimension.

The theorems on `histEFE` assume that the state counts the moves of `r` (`CountsMoves`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm Aspiration

variable {S : GameSig} {X D Ω : Type}

/-! ### Behaviours with memory and their totals -/

/-- **the data of the set-valued recursion for the metrics of active inference**: `r` is free, the
others play σ, the contributions are those of `f_{τ,o}` and `h`, factor 1, continuation `{0}`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form over ℝ
* `σ`: the state policy of the other movers
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps

The result is a `SetSpec` with values in the vectors of totals. -/
noncomputable def efeSpec (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (see : Sensor S X Ω)
    (r : S.M) (step : X → ℕ) (T : ℕ) : SetSpec G ((Fin T → Meas ℝ Ω) × ℝ) where
  free i := decide (i = r)
  σ := σ
  cm := efeCm G see r Real.log step T
  κ := fun _ => 1
  cont := fun _ => {0}

/-- the form whose states carry the history from `x₀`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `G`: the form
* `x₀`: the start state

The result is a form on the pairs of a state and a list of moves. -/
def histForm (G : EventGameForm S X ℝ D) (x₀ : X) :
    EventGameForm S (X × List (Move S X)) ℝ D :=
  G.augment (fun h _ _ _ => h) fun h e y a x' => h ++ [⟨EventGameForm.endState x₀ h, e, y, a, x'⟩]

/-- the policy on the states with a history: the behaviour `pol` at `r`'s moves, σ elsewhere.

* `S`, `X`: the signature and the states
* `σ`: the state policy of the other movers
* `r`: the agent
* `pol`: the behaviour with memory

The result is a state policy on the pairs of a state and a history. -/
def histPolicy (σ : StatePolicy S X ℝ) (r : S.M) (pol : List (Move S X) → StatePolicy S X ℝ) :
    StatePolicy S (X × List (Move S X)) ℝ :=
  fun e z => if S.owner e = r then pol z.2 e z.1 else σ e z.1

/-- **the vector of the totals of a behaviour with memory**: the value at the start of the rule
whose label is the history, for the metrics `f_{τ,o}` and `h`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `σ`: the state policy of the other movers
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps
* `x₀`: the start state
* `pol`: the behaviour with memory

The result is a vector of totals. -/
noncomputable def histTotals (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (r : S.M) (step : X → ℕ) (T : ℕ) (x₀ : X)
    (pol : List (Move S X) → StatePolicy S X ℝ) : (Fin T → Meas ℝ Ω) × ℝ :=
  (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value (efeSpec G σ see r step T) (fun _ => 0)
    (x₀, [])

/-- **the classical expected free energy of a behaviour with memory**: `classicalEFE` of the closed
policy on the states with a history; the readings are those of the form.

* `Ω`: the readings (implicit)
* `[DecidableEq Ω]`: equality in `Ω` can be decided
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`, with `[DecidableEq Ω]`: the readings
* `G`: the form
* `σ`: the state policy of the other movers
* `see`: the sensor
* `r`: the agent
* `pref`: the preference weights
* `n`: the horizon of each search for `r`'s next draw
* `x₀`: the start state
* `T`: the number of `r`'s moves
* `pol`: the behaviour with memory

The result is a real number. -/
noncomputable def histEFE [DecidableEq Ω] (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (r : S.M) (pref : Ω → ℝ) (n : ℕ) (x₀ : X) (T : ℕ)
    (pol : List (Move S X) → StatePolicy S X ℝ) : ℝ :=
  classicalEFE (histForm G x₀) (histPolicy σ r pol) (see.comap Prod.fst) r Real.log pref n (x₀, [])
    T

section Theorems

variable [WaitWF D] {G : EventGameForm S X ℝ D} {σ : StatePolicy S X ℝ} {r : S.M} {step : X → ℕ}

/-- the form whose states carry the history is well formed.

* `hG`: `G.WF`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `x₀`: the start state

The result is `(histForm G x₀).WF`. -/
theorem histForm_wf (hG : G.WF) (x₀ : X) : (histForm G x₀).WF := augment_wf G _ _ hG

omit [WaitWF D] in
/-- the count of the state counts `r`'s moves on the form whose states carry the history.

* `hstep`: `Mind.CountsMoves G r step`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `G`: the form
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `x₀`: the start state

The result is `CountsMoves (histForm G x₀) r fun z => step z.1`. -/
theorem histForm_counts (hstep : CountsMoves G r step) (x₀ : X) :
    CountsMoves (histForm G x₀) r fun z => step z.1 :=
  fun m hm => hstep m.forget ((G.augment_isMove _ _ m).1 hm).1

omit [WaitWF D] in
/-- the policy on the states with a history is a policy at the draws.

* `hσ`, `hpol`: `σ.IsPolicyAtDraws G`; `∀ (h : List (Move S X)), (pol h).IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `G`: the form
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `r`: the agent
* `x₀`: the start state
* `pol`: the behaviour, with `hpol`: a policy at the draws after every history

The result is `(histPolicy σ r pol).IsPolicyAtDraws (histForm G x₀)`. -/
theorem histPolicy_isPolicyAtDraws (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (pol : List (Move S X) → StatePolicy S X ℝ) (hpol : ∀ h, (pol h).IsPolicyAtDraws G) :
    (histPolicy σ r pol).IsPolicyAtDraws (histForm G x₀) := by
  refine ⟨fun e z a ha => ?_, fun z p hp hne => ?_⟩
  · unfold histPolicy at ha
    split_ifs at ha
    · exact (hpol z.2).onMenu _ _ _ ha
    · exact hσ.onMenu _ _ _ ha
  · obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    unfold histPolicy
    split_ifs
    · exact (hpol z.2).prob z.1 q hq hne
    · exact hσ.prob z.1 q hq hne

omit [WaitWF D] in
/-- the vector of totals of a behaviour with memory is the total of the metrics on the form whose
states carry the history.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `σ`: the state policy of the others
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps
* `x₀`: the start state
* `pol`: the behaviour

The result is the equation of `moveTotal … (x₀, [])` on `histForm G x₀` and `histTotals`. -/
theorem moveTotal_histForm (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (r : S.M) (step : X → ℕ) (T : ℕ) (x₀ : X)
    (pol : List (Move S X) → StatePolicy S X ℝ) :
    moveTotal (histForm G x₀) (histPolicy σ r pol)
        (efeCm (histForm G x₀) (see.comap Prod.fst) r Real.log (fun z => step z.1) T) (x₀, [])
      = histTotals G σ see r step T x₀ pol := by
  have ho : ∀ e z a, ownObs (histForm G x₀) (see.comap Prod.fst) e z a = ownObs G see e z.1 a := by
    intro e z a
    simp only [ownObs, histForm, augment, FinDist.map, List.map_map]
    rfl
  have hcm : efeCm (histForm G x₀) (see.comap Prod.fst) r Real.log (fun z => step z.1) T
      = fun m => efeCm G see r Real.log step T m.forget := by
    funext m
    simp only [efeCm, ownCm, efeStep, ho]
    rfl
  have hp : histPolicy σ r pol = (AspRule.ofHistory (V := (Fin T → Meas ℝ Ω) × ℝ) x₀
      (fun _ => Set.univ) pol).policy (fun i => decide (i = r)) σ := by
    funext e z
    simp only [histPolicy, AspRule.policy, AspRule.ofHistory, decide_eq_true_eq]
  have h := Staged.linear_value (histForm G x₀) (fun _ => (1 : ℝ)) (histPolicy σ r pol)
    (fun m => efeCm G see r Real.log step T m.forget) (fun _ => (1 : ℝ)) fun _ => 0
  simp only [one_smul, mul_one] at h
  rw [hcm, moveTotal, ← h, hp]
  rfl

/-- **the classical expected free energy of a behaviour with memory is the convex function `efeOf`
of its vector of totals.**

* `Ω`: the readings (implicit)
* `[DecidableEq Ω]`: equality in `Ω` can be decided
* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hn`, `hpol`: `G.rank x₀ < n`; `∀ (h : List (Move S X)), (pol h).IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`, with `[DecidableEq Ω]`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `pref`: the preference weights
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of each search for `r`'s next draw
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`
* `pol`: the behaviour, with `hpol`: a policy at the draws after every history

The result is `histEFE … pol = efeOf Real.log (fun _ => pref) (histTotals … pol)`. -/
theorem histEFE_eq [DecidableEq Ω] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω)
    (pref : Ω → ℝ) (hstep : CountsMoves G r step) (n T : ℕ) (x₀ : X) (h0 : step x₀ = 0)
    (hn : G.rank x₀ < n) (pol : List (Move S X) → StatePolicy S X ℝ)
    (hpol : ∀ h, (pol h).IsPolicyAtDraws G) :
    histEFE G σ see r pref n x₀ T pol
      = efeOf Real.log (fun _ => pref) (histTotals G σ see r step T x₀ pol) := by
  rw [histEFE, classicalEFE_eq_efeOf (histForm_wf hG x₀)
    (histPolicy_isPolicyAtDraws hσ x₀ pol hpol) _ _ _ (step := fun z => step z.1)
    (histForm_counts hstep x₀) n T (x₀, []) h0 hn,
    moveTotal_histForm]

/-- the law of the readings at a step, as a part of the vector of totals of a behaviour.

* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hpol`: `∀ (h : List (Move S X)), (pol h).IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it
* `pol`: the behaviour, with `hpol`: a policy at the draws after every history
* `τ`: the step

The result is the equation of the part `τ` and the law `obsAt` on the form with histories. -/
theorem histTotals_fst (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω)
    (hstep : CountsMoves G r step) (T : ℕ) (x₀ : X) (h0 : step x₀ = 0)
    (pol : List (Move S X) → StatePolicy S X ℝ) (hpol : ∀ h, (pol h).IsPolicyAtDraws G)
    (τ : Fin T) : (histTotals G σ see r step T x₀ pol).1 τ
      = (obsAt (histForm G x₀) (histPolicy σ r pol) (see.comap Prod.fst) r (G.rank x₀ + 1) (x₀, [])
          τ).toFinsupp := by
  rw [← moveTotal_histForm, moveTotal_efeCm (histForm_wf hG x₀)
    (histPolicy_isPolicyAtDraws hσ x₀ pol hpol) _ _ (step := fun z => step z.1)
    (histForm_counts hstep x₀) (G.rank x₀ + 1) T (x₀, []) h0
    (Nat.lt_succ_self _)]

/-- **the fixed length of the episode**: if every play has at least `T` moves of `r`, the totals of
the `f_{τ,o}` over `o` are a probability at every step, for every behaviour with memory; so each
risk term is the divergence of a probability from the preference weights.

* `hG`, `hσ`, `hstep`, `hT`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `∀ (x : X),
  G.isTerminal x = true → T ≤ step x`
* `h0`, `hpol`: `step x₀ = 0`; `∀ (h : List (Move S X)), (pol h).IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `T`: the number of steps, with `hT`: every terminal state has a count of at least `T`
* `x₀`: the start state, with `h0`: no move of `r` before it
* `pol`: the behaviour, with `hpol`: a policy at the draws after every history
* `τ`: the step

The result is `Meas.IsProb ((histTotals … pol).1 τ)`. -/
theorem histTotals_isProb (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω)
    (hstep : CountsMoves G r step) (T : ℕ) (hT : ∀ x, G.isTerminal x = true → T ≤ step x) (x₀ : X)
    (h0 : step x₀ = 0) (pol : List (Move S X) → StatePolicy S X ℝ)
    (hpol : ∀ h, (pol h).IsPolicyAtDraws G) (τ : Fin T) :
    Meas.IsProb ((histTotals G σ see r step T x₀ pol).1 τ) := by
  rw [histTotals_fst hG hσ see hstep T x₀ h0 pol hpol]
  exact (obsAt_isProb (histForm_wf hG x₀) (histPolicy_isPolicyAtDraws hσ x₀ pol hpol) _
    (step := fun z => step z.1) (histForm_counts hstep x₀) T
    (fun z hz => hT z.1 ((G.augment_isTerminal _ _ z).symm.trans hz)) (G.rank x₀ + 1) (x₀, []) h0
    (Nat.lt_succ_self _) τ τ.2).toFinsupp

/-! ### The guarantee -/

/-- **the feasible vectors are the vectors of totals of the behaviours with memory**
(`feas_eq_values_hist` for the metrics of active inference).

* `hG`, `hσ`: `G.WF`; `σ.IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps
* `x₀`: the start state
* `v`: a vector

The result is `v ∈ (efeSpec …).feas x₀ ↔` some behaviour on the menus has the totals `v`. -/
theorem mem_feas_iff (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (r : S.M)
    (step : X → ℕ) (T : ℕ) (x₀ : X) (v : (Fin T → Meas ℝ Ω) × ℝ) :
    v ∈ (efeSpec G σ see r step T).feas x₀ ↔ ∃ pol : List (Move S X) → StatePolicy S X ℝ,
      (∀ h, (pol h).IsPolicyAtDraws G) ∧ v = histTotals G σ see r step T x₀ pol := by
  rw [feas_eq_values_hist hG (efeSpec G σ see r step T) hσ (fun _ => 0) (fun _ => rfl) x₀]
  rfl

/-- **an aspiration set that meets the feasibility set at the start contains the totals of a
behaviour with memory** (`guarantee`; the convexity of the set is not used).

* `hG`, `hσ`, `hmeet`: `G.WF`; `σ.IsPolicyAtDraws G`; `(A ∩ (Mind.efeSpec G σ see r step T).feas
  x₀).Nonempty`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps
* `x₀`: the start state
* `A`: the aspiration set, with `hmeet`: it meets the feasibility set at `x₀`

The result is a behaviour on the menus with its vector of totals in `A`. -/
theorem exists_histTotals_mem (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (r : S.M)
    (step : X → ℕ) (T : ℕ) (x₀ : X) (A : Set ((Fin T → Meas ℝ Ω) × ℝ))
    (hmeet : (A ∩ (efeSpec G σ see r step T).feas x₀).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X ℝ, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      histTotals G σ see r step T x₀ pol ∈ A :=
  guarantee hG (efeSpec G σ see r step T) hσ (fun _ => 0) (fun _ => rfl) x₀ A hmeet

/-- **satisficing active inference** (task 9.3): some behaviour with memory has a classical expected
free energy of at most `G₀` exactly if the convex set `{G ≤ G₀}` meets the feasibility set at the
start.  No hypothesis on the length of the play and none on the dimension.

* `Ω`: the readings (implicit)
* `[DecidableEq Ω]`: equality in `Ω` can be decided
* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hn`: `G.rank x₀ < n`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`, with `[DecidableEq Ω]`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `pref`: the preference weights
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of each search for `r`'s next draw
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`
* `G₀`: the threshold

The result is the equivalence. -/
theorem exists_histEFE_le_iff [DecidableEq Ω] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (see : Sensor S X Ω) (pref : Ω → ℝ) (hstep : CountsMoves G r step) (n T : ℕ) (x₀ : X)
    (h0 : step x₀ = 0) (hn : G.rank x₀ < n) (G₀ : ℝ) :
    (∃ pol : List (Move S X) → StatePolicy S X ℝ, (∀ h, (pol h).IsPolicyAtDraws G) ∧
        histEFE G σ see r pref n x₀ T pol ≤ G₀)
      ↔ (efeSublevel (fun _ => pref) G₀ ∩ (efeSpec G σ see r step T).feas x₀).Nonempty := by
  constructor
  · rintro ⟨pol, hpol, hle⟩
    refine ⟨histTotals G σ see r step T x₀ pol, ⟨fun τ => ?_, ?_⟩,
      (mem_feas_iff hG hσ see r step T x₀ _).2 ⟨pol, hpol, rfl⟩⟩
    · rw [histTotals_fst hG hσ see hstep T x₀ h0 pol hpol]
      exact (obsAt_isSubProb (histForm_wf hG x₀) (histPolicy_isPolicyAtDraws hσ x₀ pol hpol) _ r
        _ _ _).1.toFinsupp
    · rwa [← histEFE_eq hG hσ see pref hstep n T x₀ h0 hn pol hpol]
  · intro hmeet
    obtain ⟨pol, hpol, hA⟩ := exists_histTotals_mem hG hσ see r step T x₀ _ hmeet
    exact ⟨pol, hpol, by rw [histEFE_eq hG hσ see pref hstep n T x₀ h0 hn pol hpol]; exact hA.2⟩

/-- **between two attained values every value of the classical expected free energy is attained** by
a behaviour with memory: an aspiration "G equals G₀" can be met wherever one behaviour has at most
and another at least this value (continuity of G along the segment of the two vectors of totals,
which lies in the feasibility set).

* `Ω`: the readings (implicit)
* `[DecidableEq Ω]`: equality in `Ω` can be decided
* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hn`, `h₁`, `h₂`, `hle₁`: `G.rank x₀ < n`; `∀ (h : List (Move S X)), (pol₁ h).IsPolicyAtDraws G`;
  `∀ (h : List (Move S X)), (pol₂ h).IsPolicyAtDraws G`; `Mind.histEFE G σ see r pref n x₀ T pol₁ ≤
  G₀`
* `hle₂`: `G₀ ≤ Mind.histEFE G σ see r pref n x₀ T pol₂`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`, with `[DecidableEq Ω]`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `pref`: the preference weights
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of each search for `r`'s next draw
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`
* `G₀`: the value
* `pol₁`, `pol₂`: two behaviours, with `h₁`, `h₂`: policies at the draws after every history, and
  `hle₁`, `hle₂`: the first has at most and the second at least the value `G₀`

The result is a behaviour on the menus with the expected free energy `G₀`. -/
theorem exists_histEFE_eq [DecidableEq Ω] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (see : Sensor S X Ω) (pref : Ω → ℝ) (hstep : CountsMoves G r step) (n T : ℕ) (x₀ : X)
    (h0 : step x₀ = 0) (hn : G.rank x₀ < n) (G₀ : ℝ)
    (pol₁ pol₂ : List (Move S X) → StatePolicy S X ℝ) (h₁ : ∀ h, (pol₁ h).IsPolicyAtDraws G)
    (h₂ : ∀ h, (pol₂ h).IsPolicyAtDraws G) (hle₁ : histEFE G σ see r pref n x₀ T pol₁ ≤ G₀)
    (hle₂ : G₀ ≤ histEFE G σ see r pref n x₀ T pol₂) :
    ∃ pol : List (Move S X) → StatePolicy S X ℝ, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      histEFE G σ see r pref n x₀ T pol = G₀ := by
  rw [histEFE_eq hG hσ see pref hstep n T x₀ h0 hn _ h₁] at hle₁
  rw [histEFE_eq hG hσ see pref hstep n T x₀ h0 hn _ h₂] at hle₂
  have hconv : Convex ℝ ((efeSpec G σ see r step T).feas x₀) :=
    (efeSpec G σ see r step T).feas_convex hG.rank_lt hσ.onMenu (fun _ => convex_singleton _) x₀
  have hf := efeOf_continuous_segment (fun _ : Fin T => pref) (histTotals G σ see r step T x₀ pol₁)
    (histTotals G σ see r step T x₀ pol₂)
  obtain ⟨t, ht, hv⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    ⟨by simpa using hle₁, by simpa using hle₂⟩
  obtain ⟨pol, hpol, he⟩ := (mem_feas_iff hG hσ see r step T x₀ _).1
    (hconv ((mem_feas_iff hG hσ see r step T x₀ _).2 ⟨pol₁, h₁, rfl⟩)
      ((mem_feas_iff hG hσ see r step T x₀ _).2 ⟨pol₂, h₂, rfl⟩) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t))
  exact ⟨pol, hpol, by rw [histEFE_eq hG hσ see pref hstep n T x₀ h0 hn pol hpol, ← he]; exact hv⟩

/-- **the satisficing vectors of totals form a convex set**: the intersection of `{G ≤ G₀}` and the
feasibility set.  (The set of behaviours itself is not convex in a natural way; the totals are.)

* `hG`, `hσ`: `G.WF`; `σ.IsPolicyAtDraws G`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy of the others, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `pref`: the preference weights of each step
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps
* `x₀`: the start state
* `G₀`: the threshold

The result is the convexity of `efeSublevel pref G₀ ∩ (efeSpec …).feas x₀`. -/
theorem satisficing_convex (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (r : S.M)
    (step : X → ℕ) (T : ℕ) (pref : Fin T → Ω → ℝ) (x₀ : X) (G₀ : ℝ) :
    Convex ℝ (efeSublevel pref G₀ ∩ (efeSpec G σ see r step T).feas x₀) :=
  (efeSublevel_convex pref G₀).inter
    ((efeSpec G σ see r step T).feas_convex hG.rank_lt hσ.onMenu (fun _ => convex_singleton _) x₀)

end Theorems

end Mind
end SafeAgents

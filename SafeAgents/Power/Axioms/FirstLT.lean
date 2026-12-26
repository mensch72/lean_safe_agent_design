import SafeAgents.Power.Axioms.FirstL
import SafeAgents.Power.Axioms.FirstT

/-!
# The first theorem of the level L without (T8-SC): `T` through `T' = K ∘ T`

Step X10 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.4), for the claims
`FirstTheoremLRound`, `FirstTheoremLRoundRA` and `FirstTheoremLRoundT4`
(`SafeAgents/Power/Axioms/FirstLRound.lean`), which do not assume (T8-SC) on `T`. The hypotheses on
`L` give (T8-SC) to `T' = K ∘ T`, and they bring the third form of `T'` back to `T`:

* **`K` and `T'`** (`firstLTK`, `firstLTTP`): `K x = Ψ δ_x`, with `Ψ = firstLOfLaw T L` the
  function of the law that (L1a) makes `L`, and `T' = K ∘ T`. Every point law at a value of `T`
  is realised (`firstLT_reproduce`: a chain model with one trajectory and the same sequence of
  `P`; `firstLT_lpAt`), so (L2a) makes `K` strictly increasing (`firstLTK_lt`) and continuous
  along the values of `T` (`firstLTK_cont`).
* **The hypotheses on `T` for `T'`** (`firstLTTP_axiomT1a` to `firstLTTP_axiomT8SC`): (T1a),
  (T2a), (T3a), (T5b), (T6), (T7d) and (T4a) pass from `T` to `T'`, and (T8-S) with (L5-S);
  (T8-SC) holds for `T'` by (P5-SC) and (L4-SC), whatever `T` is.
* **Back to `T`** (`firstLTG`, `firstLT_third`): where `T'` has the third form of
  Proposition 5, the values of `T'` cover ℝ (`firstLT_K_surj`), `G = K⁻¹` is strictly
  increasing and continuous (`firstLTG_lt`, `firstLTG_continuous`), the law of `T` is the image
  under `G` of that of `T'` (`firstLT_law`), and the image under `G` of every finite lottery is
  realised (`firstLT_lpAt_G`). (T8-S) and `shift_linear` make `G` affine on `[t*, ∞)`,
  `t* = −λ_T ld γ` (`firstLTG_shift`); (L4-SC), (L4a), (L2a) and the intermediate value theorem
  give `G (z + c) = G z + κ' c` for all `z` (`firstLTG_core`); with `G 0 = 0`, `G` is linear
  with a positive slope, and `T = κ' T'` has the third form.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). `SafeAgents/Power/Axioms/FirstLRound.lean` applies the repaired
claim `FirstTheoremTRoundSC` of the level T, proved, to `T'` (`firstTheoremLRound_of_TRoundSC`
and its two variants).
-/

open Set

namespace SafeAgents

/-! ### Plays -/

section Plays

variable {n : ℕ} {St Ar Ah Γ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- the last state of a play is terminal.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `s`: the first state (implicit)
* `rest`: the later states (implicit)
* `h`: `s :: rest` is a play of `M` (`M.IsPlay s rest`)

The result is that the last entry of `s :: rest` is a terminal state of `M`. -/
theorem firstLT_isPlay_last {M : RoundModel n St Ar Ah Γ ℝ} {s : St} {rest : List St}
    (h : M.IsPlay s rest) : M.terminal ((s :: rest).getD rest.length s) = true := by
  induction rest generalizing s with
  | nil => exact h
  | cons s' rest ih =>
    have := ih h.2.2
    rw [List.getD_eq_getElem _ _ (by simp)] at this ⊢
    simpa using this

/-- a play of `M₁`, paired with a fixed state `t₂` of a static model `M₂`, is a play of the
product `M₁.prodStatic M₂`.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, robot actions, human actions and
  goals of `M₁` and of `M₂` (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model
* `t₂`: the state of `M₂`
* `s`: the first state of the play (implicit)
* `rest`: the later states (implicit)
* `h`: `s :: rest` is a play of `M₁`

The result is that `(s, t₂) :: rest.map (·, t₂)` is a play of `M₁.prodStatic M₂`. -/
theorem firstLT_isPlay_prod {M₁ : RoundModel n St Ar Ah Γ ℝ}
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (t₂ : St₂) {s : St} {rest : List St}
    (h : M₁.IsPlay s rest) : (M₁.prodStatic M₂).IsPlay (s, t₂) (rest.map fun x => (x, t₂)) := by
  induction rest generalizing s with
  | nil => exact h
  | cons s' rest ih =>
    obtain ⟨ht, ⟨ar, har, as, has, hc⟩, hp⟩ := h
    exact ⟨ht, ⟨ar, har, as, has, FinDist.charges_map_iff.2 ⟨s', hc, rfl⟩⟩, ih hp⟩

end Plays

/-! ### One trajectory with the same sequence of `P` -/

section Reproduce

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}

/-- at a terminal state, the form of individual power counts the goals: (C2a) and (C3) make the
capability `1` for the goals met and `0` for the others.

* `lamI`: a number (implicit)
* `φ`: a function of a number (implicit)
* `hφ0`, `hφ1`, `hform`: `φ 0 = 0`; `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI *
  Real.logb 2 y`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hφ0`, `hφ1`, `hform`: the form `I = λ_I ld ∑_g φ(C)` with `φ 0 = 0`,
  `φ 1 = 1`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hA`: `(M, π)` is admissible on the Round domain
* `h`: the human
* `t`: the state (implicit)
* `ht`: `t` is terminal

The result is `I(h, t) = λ_I ld (1 + (k − 1))`, `k` the number of goals of `h` met at `t`. -/
theorem firstLT_terminal_ip (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lamI : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hA : Adm (roundDomain ℝ) M π) (h : Fin n) {t : St}
    (ht : M.terminal t = true) :
    I.val M π h t = lamI * Real.logb 2 (1 + ((M.goalCount h t - 1 : ℕ) : ℝ)) := by
  have e : ((M.goals h).map fun g => φ (C.val M π h g t)) =
      (M.goals h).map fun g => if M.target g t then φ 1 else 0 := by
    refine List.map_congr_left fun g hg => ?_
    cases htg : M.target g t
    · rw [gac_terminal h2 hA hg ht htg, hφ0]
      rfl
    · rw [gac_target h3 hA hg htg]
      rfl
  have hpos := RoundModel.goalCount_pos hA.1 h t
  rw [hform M π h t hA, e, ← Multiset.sum_coe, coe_map_ite, Nat.cast_sub hpos, hφ1]
  simp [RoundModel.goalCount, Multiset.sum_replicate, Multiset.sum_nsmul]

/-- reading a list of length `m + 1` through the indices `0, …, m`.

* `α`, `β`: the types of the entries and of the images (implicit)
* `l`: the list
* `m`: one less than its length (implicit)
* `hm`: `l.length = m + 1`
* `d`: the default entry
* `f`: the function

The result is `[f (l.getD h d) | h ∈ finRange (m + 1)] = l.map f`. -/
private theorem firstLT_map_finRange {α β : Type} (l : List α) {m : ℕ} (hm : l.length = m + 1)
    (d : α) (f : α → β) :
    (List.finRange (m + 1)).map (fun h : Fin (m + 1) => f (l.getD h d)) = l.map f := by
  apply List.ext_getElem
  · simp [hm]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [List.getD_eq_getElem]

/-- **every sequence of present aggregate power of a play is that of a play with one trajectory**:
the chain model of X7 (`chain_realised`) with the individual powers of the counted humans along
the play, and at its end the goal counts of the play's last state; (P1a) gives the same values of
`P`.

* `lamI`: a number (implicit)
* `φ`: a function of a number (implicit)
* `hlamI`, `hφc`, `hφm`, `hφ0`: `0 < lamI`; `ContinuousOn φ (Set.Icc 0 1)`; `StrictMonoOn φ (Set.Icc
  0 1)`; `φ 0 = 0`
* `hφ1`, `hform`: `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI * Real.logb 2 y`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hlamI`, `hφc`, `hφm`, `hφ0`, `hφ1`, `hform`: the form of individual
  power, `I = λ_I ld ∑_g φ(C)` with `λ_I > 0` and `φ` continuous and strictly increasing on
  `[0, 1]`, `φ 0 = 0`, `φ 1 = 1`
* `hP1`: (P1a) for `P`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `who`: the counted humans (implicit)
* `s`: the first state (implicit)
* `rest`: the later states (implicit)
* `hA`: `(M, π)` is admissible on the Round domain
* `hnd`: `who` has no repeated entries
* `hne`: `who` is not empty
* `hplay`: `s :: rest` is a play of `M`

The result is a model with `m + 1 = who.length` humans, a policy, a state `s'` and later states
`rest'`, admissible, where `s' :: rest'` is a play, the law of the later states is the point
mass at `rest'`, and the sequence of `P` (all humans counted) is that of `M` along
`s :: rest`. -/
theorem firstLT_reproduce (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y)
    (hP1 : AxiomP1a I P (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {who : List (Fin n)} {s : St}
    {rest : List St} (hA : Adm (roundDomain ℝ) M π) (hnd : who.Nodup) (hne : who ≠ [])
    (hplay : M.IsPlay s rest) :
    ∃ (m : ℕ) (St' Ar' Ah' Γ' : Type) (M' : RoundModel (m + 1) St' Ar' Ah' Γ' ℝ)
      (π' : St' → FinDist ℝ Ar') (s' : St') (rest' : List St'),
      m + 1 = who.length ∧ Adm (roundDomain ℝ) M' π' ∧ M'.IsPlay s' rest' ∧
      (M'.restLaw π' M'.joint s').toFinsupp = Meas.pure rest' ∧
      ppSeq P M' π' (List.finRange (m + 1)) s' rest' = ppSeq P M π who s rest := by
  obtain ⟨m, hm⟩ : ∃ m, who.length = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (by simpa using hne)
  set L := rest.length with hL
  set st : ℕ → St := fun u => (s :: rest).getD u s with hst
  set xs : ℕ → Fin (m + 1) → ℝ := fun u h => I.val M π (who.getD h (who.head hne)) (st u) with hxs
  set js : Fin (m + 1) → ℕ := fun h => M.goalCount (who.getD h (who.head hne)) (st L) - 1 with hjs
  obtain ⟨vss, -, hA', hplay', -, hI, hIL⟩ := chain_realised h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1
    hform m L xs (fun u _ h => firstP_ip_nonneg h2 h3 h4 h5 hlamI hφm hφ0 hφ1 hform hA _ _) js
  refine ⟨m, _, _, _, _, chainModel m L vss js (gacInv C), unitPolicy, .node 0,
    (List.range L).map fun u => .node (u + 1), hm.symm, hA', hplay', ?_, ?_⟩
  · have e := chainModel_restLawAux_joint m L vss js (gacInv C) L 0 (Nat.zero_add L)
    simp only [Nat.zero_add] at e
    rw [RoundForm.restLaw,
      show (chainModel m L vss js (gacInv C)).rank (.node 0) = L from Nat.sub_zero L, e]
  · have hterm := firstLT_isPlay_last hplay
    have hIu : ∀ u ≤ L, ∀ h : Fin (m + 1),
        I.val (chainModel m L vss js (gacInv C)) unitPolicy h (.node u) =
          I.val M π (who.getD h (who.head hne)) (st u) := by
      intro u hu h
      rcases lt_or_eq_of_le hu with hu | rfl
      · exact hI u hu h
      · rw [hIL h, firstLT_terminal_ip h2 h3 hφ0 hφ1 hform hA _ hterm]
    have hPu : ∀ u ≤ L, P.val (chainModel m L vss js (gacInv C)) unitPolicy
        (List.finRange (m + 1)) (.node u) = P.val M π who (st u) := by
      intro u hu
      refine hP1 _ _ _ ⟨_, _, _, _, _, _, _, _, _, hA', List.nodup_finRange _,
        List.ne_nil_of_mem (List.mem_finRange 0), ?_, rfl⟩ ⟨_, _, _, _, _, _, _, _, _, hA, hnd,
        hne, rfl, rfl⟩
      rw [ipProfile, ipProfile, ← firstLT_map_finRange who hm (who.head hne)]
      exact congrArg _ (List.map_congr_left fun h _ => hIu u hu h)
    have e1 : (ChainSt.node (n := m) 0 :: (List.range L).map fun u => ChainSt.node (u + 1)) =
        (List.range (L + 1)).map ChainSt.node := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have e2 : (s :: rest).map (fun x => P.val M π who x) =
        (List.range (L + 1)).map fun u => P.val M π who (st u) := by
      apply List.ext_getElem
      · simp [hL]
      · intro i h₁ h₂
        simp only [List.getElem_map, List.getElem_range, hst]
        rw [List.getD_eq_getElem _ _ (by simpa using h₁)]
    rw [ppSeq, ppSeq, e1, e2, List.map_map]
    exact List.map_congr_left fun u hu => hPu u (by simpa [Nat.lt_succ_iff] using hu)

end Reproduce

/-! ### `K` and `T' = K ∘ T` -/

section KT

/-- **`K x = Ψ δ_x`**: long-term power read on the point law at `x`, with `Ψ = firstLOfLaw T L`.

* `T`: the object of trajectory-specific aggregate power
* `L`: the object of long-term power
* `x`: the value of `T`

The result is `firstLOfLaw T L δ_x`. -/
noncomputable def firstLTK (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (x : ℝ) : ℝ :=
  firstLOfLaw T L (Finsupp.single x 1)

/-- **`T' = K ∘ T`**: the object of trajectory-specific power that applies `K = firstLTK T L`
to each value of `T`.

* `T`: the object of trajectory-specific aggregate power
* `L`: the object of long-term power

The result is the object with value `K (T(s, rest))` at every model, policy, list of counted
humans and trajectory. -/
noncomputable def firstLTTP (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) : RoundTPObject ℝ :=
  ⟨fun M π who s rest => firstLTK T L (T.val M π who s rest)⟩

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

/-- the realised pairs of `T' = K ∘ T` are the images under `K` of those of `T`.

* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `𝒟`: the domain (implicit)
* `xs`: the sequence of present aggregate power (implicit)
* `v`: the value (implicit)

The result is `TPAt P T' 𝒟 xs v ↔ ∃ x, TPAt P T 𝒟 xs x ∧ K x = v`. -/
theorem firstLTTP_tpAt {𝒟 : RoundDomain ℝ} {xs : List ℝ} {v : ℝ} :
    TPAt P (firstLTTP T L) 𝒟 xs v ↔ ∃ x, TPAt P T 𝒟 xs x ∧ firstLTK T L x = v := by
  constructor
  · rintro ⟨n, St, Ar, Ah, Γ, M, π, who, s, rest, hA, hnd, hne, hp, hxs, rfl⟩
    exact ⟨_, ⟨n, St, Ar, Ah, Γ, M, π, who, s, rest, hA, hnd, hne, hp, hxs, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨n, St, Ar, Ah, Γ, M, π, who, s, rest, hA, hnd, hne, hp, hxs, rfl⟩, rfl⟩
    exact ⟨n, St, Ar, Ah, Γ, M, π, who, s, rest, hA, hnd, hne, hp, hxs, rfl⟩

/-- with a single trajectory, the law of a value is a point law.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `s`: the state (implicit)
* `rest`: the single trajectory (implicit)
* `h`: the law of the later states at `s` is the point mass at `rest`
* `f`: the value of a trajectory

The result is `valueLaw (M.restLaw π M.joint s) f = δ_(f rest)`. -/
theorem firstLT_valueLaw_pure {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} {s : St} {rest : List St}
    (h : (M.restLaw π M.joint s).toFinsupp = Meas.pure rest) (f : List St → ℝ) :
    valueLaw (M.restLaw π M.joint s) f = Finsupp.single (f rest) 1 := by
  rw [valueLaw, FinDist.toFinsupp_map, h, Meas.map, Meas.pure, Finsupp.mapDomain_single]

/-- a single trajectory stays single in the product with a static model.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, robot actions, human actions and
  goals of `M` and of `M₂` (implicit)
* `M`: the model (implicit)
* `M₂`: the static model
* `π`: the robot's policy (implicit)
* `s`: the state (implicit)
* `rest`: the single trajectory (implicit)
* `h`: the law of the later states at `s` is the point mass at `rest`
* `t₂`: the state of `M₂`

The result is that the law of the later states of `M.prodStatic M₂` at `(s, t₂)` is the point
mass at `rest.map (·, t₂)`. -/
theorem firstLT_pure_prod {n : ℕ} {St Ar Ah Γ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ)
    {π : St → FinDist ℝ Ar} {s : St} {rest : List St}
    (h : (M.restLaw π M.joint s).toFinsupp = Meas.pure rest) (t₂ : St₂) :
    ((M.prodStatic M₂).restLaw (RoundModel.staticPolicy π) (M.prodStatic M₂).joint
      (s, t₂)).toFinsupp = Meas.pure (rest.map fun x => (x, t₂)) := by
  rw [prodStatic_restLaw_joint, FinDist.toFinsupp_map, h, Meas.map, Meas.pure,
    Finsupp.mapDomain_single]
  rfl

/-- **every point law at a value of `T` is realised**, with value `K x` of `L`: a play with one
trajectory and the same sequence of `P` (`firstLT_reproduce`) has the same value of `T` by (T1a).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `xs`: the sequence of present aggregate power (implicit)
* `x`: the value of `T` (implicit)
* `hx`: `(xs, x)` is a realised pair of `T`

The result is `LPAt T L (roundDomain ℝ) δ_x (K x)`. -/
theorem firstLT_lpAt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ)) {xs : List ℝ}
    {x : ℝ} (hx : TPAt P T (roundDomain ℝ) xs x) :
    LPAt T L (roundDomain ℝ) (Finsupp.single x 1) (firstLTK T L x) := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨n, St, Ar, Ah, Γ, M, π, who, s, rest, hA, hnd, hne, hplay, rfl, rfl⟩ := hx
  obtain ⟨m, St', Ar', Ah', Γ', M', π', s', rest', -, hA', hplay', hpure, hseq⟩ :=
    firstLT_reproduce h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hP1 hA hnd hne hplay
  have hT := hT1 _ _ _ ⟨_, _, _, _, _, M', π', List.finRange (m + 1), s', rest', hA',
    List.nodup_finRange _, List.ne_nil_of_mem (List.mem_finRange 0), hplay', hseq, rfl⟩
    ⟨_, _, _, _, _, M, π, who, s, rest, hA, hnd, hne, hplay, rfl, rfl⟩
  have hl : LPAt T L (roundDomain ℝ) (Finsupp.single (T.val M π who s rest) 1)
      (L.val M' π' (List.finRange (m + 1)) s') :=
    ⟨_, _, _, _, _, M', π', _, s', hA', List.nodup_finRange _,
      List.ne_nil_of_mem (List.mem_finRange 0), by rw [firstLT_valueLaw_pure hpure, hT], rfl⟩
  rwa [firstLTK, firstLOfLaw_eq hL1 hl]

/-- **`K` is strictly increasing on the values of `T`**, by the raising part of (L2a).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `xs`, `ys`: the sequences of present aggregate power (implicit)
* `x`, `y`: the values of `T` (implicit)
* `hx`, `hy`: `(xs, x)` and `(ys, y)` are realised pairs of `T`
* `hxy`: `x < y`

The result is `K x < K y`. -/
theorem firstLTK_lt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {xs ys : List ℝ} {x y : ℝ}
    (hx : TPAt P T (roundDomain ℝ) xs x) (hy : TPAt P T (roundDomain ℝ) ys y) (hxy : x < y) :
    firstLTK T L x < firstLTK T L y :=
  hL2.1 _ _ _ _ (firstLT_lpAt h2 h3 h4 h5 hIP hP1 hT1 hL1 hx)
    (firstLT_lpAt h2 h3 h4 h5 hIP hP1 hT1 hL1 hy) ⟨0, 1, x, y, one_pos, hxy, by simp, by simp⟩

/-- `K` reflects and preserves the strict order on the values of `T` (`firstLTK_lt`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `xs`, `ys`: the sequences of present aggregate power (implicit)
* `x`, `y`: the values of `T` (implicit)
* `hx`, `hy`: `(xs, x)` and `(ys, y)` are realised pairs of `T`

The result is `K x < K y ↔ x < y`. -/
theorem firstLTK_lt_iff (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {xs ys : List ℝ} {x y : ℝ}
    (hx : TPAt P T (roundDomain ℝ) xs x) (hy : TPAt P T (roundDomain ℝ) ys y) :
    firstLTK T L x < firstLTK T L y ↔ x < y := by
  refine ⟨fun h => ?_, firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hx hy⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h' | rfl
  · exact lt_asymm h (firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hy hx h')
  · exact lt_irrefl _ h

/-- **`K` is continuous along the values of `T`**, by the continuity part of (L2a) on point
laws.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `xs`: the sequence of present aggregate power (implicit)
* `x`: the value of `T` (implicit)
* `hx`: `(xs, x)` is a realised pair of `T`
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is a `δ > 0` with `|K y − K x| < ε` for every value `y` of `T` with `|y − x| < δ`. -/
theorem firstLTK_cont (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {xs : List ℝ} {x : ℝ}
    (hx : TPAt P T (roundDomain ℝ) xs x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (ys : List ℝ) (y : ℝ), TPAt P T (roundDomain ℝ) ys y → |y - x| < δ →
      |firstLTK T L y - firstLTK T L x| < ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := hL2.2 _ _ (firstLT_lpAt h2 h3 h4 h5 hIP hP1 hT1 hL1 hx) (|x| + 1) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun ys y hy hxy => ?_⟩
  refine h _ _ (firstLT_lpAt h2 h3 h4 h5 hIP hP1 hT1 hL1 hy) (fun z hz => ?_)
    (nearLaw_single (lt_of_lt_of_le hxy (min_le_left _ _)))
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
  have h₁ := lt_of_lt_of_le hxy (min_le_right _ _)
  have h₂ := abs_sub_abs_le_abs_sub y x
  linarith

end KT

/-! ### The hypotheses on `T` for `T'` -/

section TAxioms

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

/-- **(T1a) for `T' = K ∘ T`**: `T'` is a function of the sequence of `P` where `T` is.

* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `hT1`: (T1a) for `T`

The result is (T1a) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT1a (hT1 : AxiomT1a P T (roundDomain ℝ)) :
    AxiomT1a P (firstLTTP T L) (roundDomain ℝ) := by
  intro xs v v' h h'
  obtain ⟨x, hx, rfl⟩ := firstLTTP_tpAt.1 h
  obtain ⟨x', hx', rfl⟩ := firstLTTP_tpAt.1 h'
  rw [hT1 xs x x' hx hx']

/-- **(T2a) for `T' = K ∘ T`**: `K` is strictly increasing (`firstLTK_lt`) and continuous along
the values of `T` (`firstLTK_cont`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT2`: (T2a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T2a) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT2a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT2 : AxiomT2a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT2a P (firstLTTP T L) (roundDomain ℝ) := by
  refine ⟨fun a b x y v w hv hw hxy => ?_, fun xs v hv ε hε => ?_⟩
  · obtain ⟨v₀, hv₀, rfl⟩ := firstLTTP_tpAt.1 hv
    obtain ⟨w₀, hw₀, rfl⟩ := firstLTTP_tpAt.1 hw
    exact firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hv₀ hw₀ (hT2.1 a b x y v₀ w₀ hv₀ hw₀ hxy)
  · obtain ⟨x, hx, rfl⟩ := firstLTTP_tpAt.1 hv
    obtain ⟨δ₁, hδ₁, hK⟩ := firstLTK_cont h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hx hε
    obtain ⟨δ, hδ, hc⟩ := hT2.2 xs x hx δ₁ hδ₁
    refine ⟨δ, hδ, fun ys v' hv' hnear => ?_⟩
    obtain ⟨y, hy, rfl⟩ := firstLTTP_tpAt.1 hv'
    exact hK ys y hy (hc ys y hy hnear)

/-- **(T3a) for `T' = K ∘ T`**: `K` is strictly increasing (`firstLTK_lt_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT3`: (T3a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T3a) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT3a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT3 : AxiomT3a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT3a P (firstLTTP T L) (roundDomain ℝ) := by
  intro a b a' b' z z' v w v' w' hlen hv hw hv' hw'
  obtain ⟨v₀, hv₀, rfl⟩ := firstLTTP_tpAt.1 hv
  obtain ⟨w₀, hw₀, rfl⟩ := firstLTTP_tpAt.1 hw
  obtain ⟨v₁, hv₁, rfl⟩ := firstLTTP_tpAt.1 hv'
  obtain ⟨w₁, hw₁, rfl⟩ := firstLTTP_tpAt.1 hw'
  rw [firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hv₀ hw₀,
    firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hv₁ hw₁]
  exact hT3 a b a' b' z z' v₀ w₀ v₁ w₁ hlen hv₀ hw₀ hv₁ hw₁

/-- **(T5b) for `T' = K ∘ T`**: `K` is strictly increasing (`firstLTK_lt_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT5`: (T5b) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T5b) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT5b (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT5 : AxiomT5b P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT5b P (firstLTTP T L) (roundDomain ℝ) := by
  intro xs ys z a b a' b' ha hb ha' hb'
  obtain ⟨a₀, ha₀, rfl⟩ := firstLTTP_tpAt.1 ha
  obtain ⟨b₀, hb₀, rfl⟩ := firstLTTP_tpAt.1 hb
  obtain ⟨a₁, ha₁, rfl⟩ := firstLTTP_tpAt.1 ha'
  obtain ⟨b₁, hb₁, rfl⟩ := firstLTTP_tpAt.1 hb'
  rw [firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ha₀ hb₀,
    firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ha₁ hb₁]
  exact hT5 xs ys z a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁

/-- **(T6) for `T' = K ∘ T`**: `K` is strictly increasing (`firstLTK_lt`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT6`: (T6) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T6) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT6 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT6 : AxiomT6 P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT6 P (firstLTTP T L) (roundDomain ℝ) := by
  intro zs x y a b hxy ha hb
  obtain ⟨a₀, ha₀, rfl⟩ := firstLTTP_tpAt.1 ha
  obtain ⟨b₀, hb₀, rfl⟩ := firstLTTP_tpAt.1 hb
  exact firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ha₀ hb₀ (hT6 zs x y a₀ b₀ hxy ha₀ hb₀)

/-- **(T7d) for `T' = K ∘ T`**: `K` is strictly increasing (`firstLTK_lt_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT7`: (T7d) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T7d) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT7d (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT7 : AxiomT7d P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT7d P (firstLTTP T L) (roundDomain ℝ) := by
  intro xs ys δ a b a' b' hδ hlen ha hb ha' hb' hab
  obtain ⟨a₀, ha₀, rfl⟩ := firstLTTP_tpAt.1 ha
  obtain ⟨b₀, hb₀, rfl⟩ := firstLTTP_tpAt.1 hb
  obtain ⟨a₁, ha₁, rfl⟩ := firstLTTP_tpAt.1 ha'
  obtain ⟨b₁, hb₁, rfl⟩ := firstLTTP_tpAt.1 hb'
  rw [firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ha₀ hb₀] at hab
  exact firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ha₁ hb₁
    (hT7 xs ys δ a₀ b₀ a₁ b₁ hδ hlen ha₀ hb₀ ha₁ hb₁ hab)

/-- **(T4a) for `T' = K ∘ T`**: `K` is continuous along the values of `T` (`firstLTK_cont`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT4`: (T4a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`

The result is (T4a) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT4a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT4 : AxiomT4a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ)) :
    AxiomT4a P (firstLTTP T L) (roundDomain ℝ) := by
  intro xs v hv ε hε
  obtain ⟨x, hx, rfl⟩ := firstLTTP_tpAt.1 hv
  obtain ⟨δ₁, hδ₁, hK⟩ := firstLTK_cont h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hx hε
  obtain ⟨B, hB⟩ := hT4 xs x hx δ₁ hδ₁
  refine ⟨B, fun y v' hv' hy => ?_⟩
  obtain ⟨x', hx', rfl⟩ := firstLTTP_tpAt.1 hv'
  exact hK _ x' hx' (hB y x' hx' hy)

/-- **(T8-S) for `T' = K ∘ T`**: (T8-S) for `T` makes the value at the product
the sum of the two values; with one trajectory (`firstLT_reproduce`) and (L5-S), `K` of the
sum is the sum of the values of `K`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT8`: (T8-S) for `T`
* `hL1`: (L1a) for `L`
* `hL5`: (L5-S) for `L`

The result is (T8-S) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT8S (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT8 : AxiomT8S T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL5 : AxiomL5S L (roundDomain ℝ)) :
    AxiomT8S (firstLTTP T L) (roundDomain ℝ) := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ rest₁ hA₁ hA₂ hst hD hplay
  show firstLTK T L (T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)
      (rest₁.map fun s => (s, t₂))) =
    firstLTK T L (T.val M₁ π₁ [0] s₁ rest₁) + firstLTK T L (T.val M₂ π₂ [0] t₂ [])
  rw [hT8 M₁ π₁ M₂ π₂ s₁ t₂ rest₁ hA₁ hA₂ hst hD hplay]
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨m, St', Ar', Ah', Γ', M', π', s', rest', hm, hA', hplay', hpure, hseq⟩ :=
    firstLT_reproduce h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hP1 hA₁ (List.nodup_singleton 0)
      (List.cons_ne_nil _ _) hplay
  obtain rfl : m = 0 := by simpa using hm
  have hfr : List.finRange (0 + 1) = [0] := by decide
  rw [hfr] at hseq
  have hx : T.val M' π' [0] s' rest' = T.val M₁ π₁ [0] s₁ rest₁ :=
    hT1 _ _ _ ⟨_, _, _, _, _, M', π', [0], s', rest', hA', List.nodup_singleton 0,
      List.cons_ne_nil _ _, hplay', hseq, rfl⟩
      ⟨_, _, _, _, _, M₁, π₁, [0], s₁, rest₁, hA₁, List.nodup_singleton 0,
        List.cons_ne_nil _ _, hplay, rfl, rfl⟩
  have hprod : (roundDomain ℝ) (M'.prodStatic M₂) := RoundModel.prodStatic_wf M' M₂ hA'.1 hA₂.1
  have hAp : Adm (roundDomain ℝ) (M'.prodStatic M₂) (RoundModel.staticPolicy π') :=
    ⟨hprod, staticPolicy_isPolicy _ hA'.2⟩
  have hTp := hT8 M' π' M₂ π₂ s' t₂ rest' hA' hA₂ hst hprod hplay'
  rw [hx] at hTp
  have e₁ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M', π', [0], s', hA', List.nodup_singleton 0,
    List.cons_ne_nil _ _, (firstLT_valueLaw_pure hpure _).trans (by rw [hx]), rfl⟩
  have e₂ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M'.prodStatic M₂, RoundModel.staticPolicy π', [0],
    (s', t₂), hAp, List.nodup_singleton 0, List.cons_ne_nil _ _,
    (firstLT_valueLaw_pure (firstLT_pure_prod M₂ hpure t₂) _).trans (by rw [hTp]), rfl⟩
  have e₃ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M₂, π₂, [0], t₂, hA₂, List.nodup_singleton 0,
    List.cons_ne_nil _ _, (by
      rw [RoundModel.trajRestLaw_terminal (hst t₂), valueLaw, FinDist.toFinsupp_map,
        FinDist.toFinsupp_pure, Meas.map, Meas.pure, Finsupp.mapDomain_single] :
      valueLaw (M₂.restLaw π₂ M₂.joint t₂) (T.val M₂ π₂ [0] t₂) =
        Finsupp.single (T.val M₂ π₂ [0] t₂ []) 1), rfl⟩
  simp only [firstLTK]
  rw [e₁, e₂, e₃]
  exact hL5 M' π' M₂ π₂ s' t₂ hA' hA₂ hst hprod

/-- **(T8-SC) for `T' = K ∘ T`, whatever `T` is**: with one trajectory (`firstLT_reproduce`),
(P5-SC) shifts the sequence of `P` at the product with a static model by the same amount as at
the product of the chain model with `staticModel ℝ (m + 1) k`, so (T1a) gives the same values of
`T`, and (L4-SC) the same difference of `K`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hP5`: (P5-SC) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL4`: (L4-SC) for `L`

The result is (T8-SC) for `T'` on the Round domain. -/
theorem firstLTTP_axiomT8SC (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP5 : AxiomP5SC P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL4 : AxiomL4SC L (roundDomain ℝ)) :
    AxiomT8SC (firstLTTP T L) (roundDomain ℝ) := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  have key : ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (who : List (Fin n)) (s : St₁) (rest : List St₁)
      (t₂ : St₂) (k : ℕ),
      Adm (roundDomain ℝ) M₁ π₁ → (roundDomain ℝ) M₂ → M₂.IsStatic →
      (roundDomain ℝ) (M₁.prodStatic M₂) → who.Nodup → who ≠ [] →
      M₁.IsPlay s rest → M₂.GoalCountIs who t₂ k →
      ∃ (m : ℕ) (St' Ar' Ah' Γ' : Type) (M' : RoundModel (m + 1) St' Ar' Ah' Γ' ℝ)
        (π' : St' → FinDist ℝ Ar') (s' : St'), m + 1 = who.length ∧ 0 < k ∧
        Adm (roundDomain ℝ) M' π' ∧
        (roundDomain ℝ) (M'.prodStatic (staticModel ℝ (m + 1) k)) ∧
        firstLTK T L (T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
            (rest.map fun x => (x, t₂))) - firstLTK T L (T.val M₁ π₁ who s rest) =
          L.val (M'.prodStatic (staticModel ℝ (m + 1) k)) (RoundModel.staticPolicy π')
            (List.finRange (m + 1)) (s', ()) - L.val M' π' (List.finRange (m + 1)) s' := by
    intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s rest t₂ k hA₁ hM₂ hst hD hnd hne hplay hk
    have hk0 : 0 < k := by
      obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil who hne
      rw [← hk h hh]
      exact RoundModel.goalCount_pos hM₂ h t₂
    obtain ⟨m, St', Ar', Ah', Γ', M', π', s', rest', hm, hA', hplay', hpure, hseq⟩ :=
      firstLT_reproduce h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hP1 hA₁ hnd hne hplay
    set S := staticModel ℝ (m + 1) k with hS
    have hSwf : (roundDomain ℝ) S := staticModel_wf (m + 1) hk0
    have hSst : S.IsStatic := staticModel_isStatic ℝ (m + 1) k
    have hSgc : S.GoalCountIs (List.finRange (m + 1)) () k :=
      fun h _ => staticModel_goalCount ℝ (m + 1) k h
    have hnd' := List.nodup_finRange (m + 1)
    have hne' : List.finRange (m + 1) ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
    have hprod : (roundDomain ℝ) (M'.prodStatic S) := RoundModel.prodStatic_wf M' S hA'.1 hSwf
    have hAp : Adm (roundDomain ℝ) (M'.prodStatic S) (RoundModel.staticPolicy π') :=
      ⟨hprod, staticPolicy_isPolicy _ hA'.2⟩
    have hAD : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
      ⟨hD, staticPolicy_isPolicy _ hA₁.2⟩
    have hlen : (List.finRange (m + 1)).length = who.length := by rw [List.length_finRange, hm]
    set d := P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) -
      P.val M₁ π₁ who s with hd
    have hd' : ∀ x, P.val (M'.prodStatic S) (RoundModel.staticPolicy π') (List.finRange (m + 1))
        (x, ()) = P.val M' π' (List.finRange (m + 1)) x + d := fun x => by
      have := hP5 M' π' S (List.finRange (m + 1)) x () M₁ π₁ M₂ who s t₂ k hA' hSwf hSst hprod
        hnd' hne' hA₁ hM₂ hst hD hnd hne hlen hSgc hk
      linarith
    have hd₁ : ∀ z, P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (z, t₂) =
        P.val M₁ π₁ who z + d := fun z => by
      have := hP5 M₁ π₁ M₂ who z t₂ M₁ π₁ M₂ who s t₂ k hA₁ hM₂ hst hD hnd hne hA₁ hM₂ hst hD hnd
        hne rfl hk hk
      linarith
    have hseqp : ppSeq P (M'.prodStatic S) (RoundModel.staticPolicy π') (List.finRange (m + 1))
        (s', ()) (rest'.map fun x => (x, ())) = ppSeq P (M₁.prodStatic M₂)
          (RoundModel.staticPolicy π₁) who (s, t₂) (rest.map fun x => (x, t₂)) := by
      have e₁ : ppSeq P (M'.prodStatic S) (RoundModel.staticPolicy π') (List.finRange (m + 1))
          (s', ()) (rest'.map fun x => (x, ())) =
          (ppSeq P M' π' (List.finRange (m + 1)) s' rest').map (· + d) := by
        simp only [ppSeq, List.map_cons, List.map_map, Function.comp_def, hd']
      have e₂ : ppSeq P (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
          (rest.map fun x => (x, t₂)) = (ppSeq P M₁ π₁ who s rest).map (· + d) := by
        simp only [ppSeq, List.map_cons, List.map_map, Function.comp_def, hd₁]
      rw [e₁, e₂, hseq]
    have hx := hT1 _ _ _ ⟨_, _, _, _, _, M', π', _, s', rest', hA', hnd', hne', hplay', hseq, rfl⟩
      ⟨_, _, _, _, _, M₁, π₁, who, s, rest, hA₁, hnd, hne, hplay, rfl, rfl⟩
    have hy := hT1 _ _ _ ⟨_, _, _, _, _, M'.prodStatic S, RoundModel.staticPolicy π', _, (s', ()),
      _, hAp, hnd', hne', firstLT_isPlay_prod S () hplay', hseqp, rfl⟩
      ⟨_, _, _, _, _, M₁.prodStatic M₂, RoundModel.staticPolicy π₁, who, (s, t₂), _, hAD, hnd,
        hne, firstLT_isPlay_prod M₂ t₂ hplay, rfl, rfl⟩
    have e₁ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M', π', _, s', hA', hnd', hne',
      (firstLT_valueLaw_pure hpure _).trans (by rw [hx]), rfl⟩
    have e₂ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M'.prodStatic S, RoundModel.staticPolicy π', _,
      (s', ()), hAp, hnd', hne',
      (firstLT_valueLaw_pure (firstLT_pure_prod S hpure ()) _).trans (by rw [hy]), rfl⟩
    exact ⟨m, St', Ar', Ah', Γ', M', π', s', hm, hk0, hA', hprod, by
      simp only [firstLTK]; rw [e₁, e₂]⟩
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s rest t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
    Γ₂' M₁' π₁' M₂' who' s' rest' t₂' k hA₁ hM₂ hst hD hnd hne hplay hA₁' hM₂' hst' hD' hnd' hne'
    hplay' hlen hk hk'
  obtain ⟨m, _, _, _, _, M', π', x', hm, hk0, hA', hprod, e⟩ :=
    key M₁ π₁ M₂ who s rest t₂ k hA₁ hM₂ hst hD hnd hne hplay hk
  obtain ⟨m', _, _, _, _, M'', π'', x'', hm', -, hA'', hprod', e'⟩ :=
    key M₁' π₁' M₂' who' s' rest' t₂' k hA₁' hM₂' hst' hD' hnd' hne' hplay' hk'
  show firstLTK T L _ - firstLTK T L _ = firstLTK T L _ - firstLTK T L _
  rw [e, e']
  exact hL4 M' π' (staticModel ℝ (m + 1) k) (List.finRange (m + 1)) x' () M'' π''
    (staticModel ℝ (m' + 1) k) (List.finRange (m' + 1)) x'' () k hA' (staticModel_wf _ hk0)
    (staticModel_isStatic ℝ _ k) hprod (List.nodup_finRange _)
    (List.ne_nil_of_mem (List.mem_finRange 0)) hA'' (staticModel_wf _ hk0)
    (staticModel_isStatic ℝ _ k) hprod' (List.nodup_finRange _)
    (List.ne_nil_of_mem (List.mem_finRange 0)) (by simp only [List.length_finRange]; omega)
    (fun h _ => staticModel_goalCount ℝ _ k h) (fun h _ => staticModel_goalCount ℝ _ k h)

end TAxioms

/-! ### From `T'` back to `T` -/

section G

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

open Classical in
/-- **`G`, the inverse of `K` on the values of `T`**: a value `x` of `T` with `K x = z` where one
exists (chosen), and `0` otherwise.

* `P`: the object of present aggregate power
* `T`: the object of trajectory-specific aggregate power
* `L`: the object of long-term power
* `z`: the value of `T' = K ∘ T`

The result is that value of `T`. -/
noncomputable def firstLTG (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (L : RoundLPObject ℝ)
    (z : ℝ) : ℝ :=
  if h : ∃ x, (∃ xs, TPAt P T (roundDomain ℝ) xs x) ∧ firstLTK T L x = z then h.choose else 0

/-- `G z` is a value of `T` with `K (G z) = z` where such a value exists.

* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `z`: the value (implicit)
* `h`: some value `x` of `T` has `K x = z`

The result is that `G z` is a value of `T` and `K (G z) = z`. -/
theorem firstLTG_spec {z : ℝ}
    (h : ∃ x, (∃ xs, TPAt P T (roundDomain ℝ) xs x) ∧ firstLTK T L x = z) :
    (∃ xs, TPAt P T (roundDomain ℝ) xs (firstLTG P T L z)) ∧
      firstLTK T L (firstLTG P T L z) = z := by
  rw [firstLTG]
  split_ifs
  exact h.choose_spec

/-- `G` inverts `K` on the values of `T` (`firstLTK_lt`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `xs`: the sequence of present aggregate power (implicit)
* `x`: the value of `T` (implicit)
* `hx`: `(xs, x)` is a realised pair of `T`

The result is `G (K x) = x`. -/
theorem firstLTG_K (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {xs : List ℝ} {x : ℝ}
    (hx : TPAt P T (roundDomain ℝ) xs x) : firstLTG P T L (firstLTK T L x) = x := by
  obtain ⟨⟨ys, hy⟩, hK⟩ := firstLTG_spec (P := P) (T := T) (L := L) ⟨x, ⟨xs, hx⟩, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hy hx h).ne hK
  · exact (firstLTK_lt h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hx hy h).ne' hK

/-- the trajectories of positive probability under the robot's policy are plays.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `s`: the state (implicit)
* `hA`: `(M, π)` is admissible on the Round domain
* `rest`: the later states (implicit)
* `h`: `rest` has positive probability in the law of the later states at `s`

The result is `M.IsPlay s rest`. -/
theorem firstLT_support {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} {s : St} (hA : Adm (roundDomain ℝ) M π) {rest : List St}
    (h : rest ∈ (M.restLaw π M.joint s).toFinsupp.support) : M.IsPlay s rest := by
  have hμ0 : ∀ r, 0 ≤ (M.restLaw π M.joint s).toFinsupp r :=
    ((RoundModel.trajRestLaw_isProb hA.1 hA.2 hA.1.joint_joint s).toFinsupp).1
  exact RoundModel.isPlay_of_restLaw_pos hA.1 hA.2 hA.1.joint_joint
    (lt_of_le_of_ne (hμ0 rest) (Ne.symm (Finsupp.mem_support_iff.1 h)))

/-- every value of positive probability in the law of a value is taken on a play.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `s`: the state (implicit)
* `hA`: `(M, π)` is admissible on the Round domain
* `f`: the value of a trajectory
* `x`: the value (implicit)
* `hx`: `x` has positive probability in the law of `f`

The result is a play `s :: rest` with `f rest = x`. -/
theorem firstLT_mem_support {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} {s : St} (hA : Adm (roundDomain ℝ) M π) (f : List St → ℝ) {x : ℝ}
    (hx : x ∈ (valueLaw (M.restLaw π M.joint s) f).support) :
    ∃ rest, M.IsPlay s rest ∧ f rest = x := by
  classical
  rw [valueLaw, FinDist.toFinsupp_map, Meas.map] at hx
  obtain ⟨rest, hr, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨rest, firstLT_support hA hr, rfl⟩

/-- **the law of `T` is the image under `G` of the law of `T'`** (`firstLTG_K`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, robot actions, human actions and goals (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `who`: the counted humans (implicit)
* `s`: the state (implicit)
* `hA`: `(M, π)` is admissible on the Round domain
* `hnd`: `who` has no repeated entries
* `hne`: `who` is not empty

The result is `valueLaw (T(s, ·)) = G_* valueLaw (T'(s, ·))`. -/
theorem firstLT_law (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {who : List (Fin n)} {s : St}
    (hA : Adm (roundDomain ℝ) M π) (hnd : who.Nodup) (hne : who ≠ []) :
    valueLaw (M.restLaw π M.joint s) (T.val M π who s) = Finsupp.mapDomain (firstLTG P T L)
      (valueLaw (M.restLaw π M.joint s) ((firstLTTP T L).val M π who s)) := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map, Meas.map, Meas.map,
    ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun rest hr => ?_
  exact (firstLTG_K h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 ⟨_, _, _, _, _, M, π, who, s, rest, hA, hnd,
    hne, firstLT_support hA hr, rfl, rfl⟩).symm

/-- **the values of `K` on the values of `T` cover ℝ** when `T'` has the third form: the lottery
model of X9 realises every point law of `T'` (`firstL_realise_law`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hPP`: the log-sum form `PPLogSumForm` of present aggregate power
* `hT'`: the third form of Proposition 5 for `T' = firstLTTP T L` (`TPThirdForm`)
* `z`: the target value

The result is a value `x` of `T` with `K x = z`. -/
theorem firstLT_K_surj (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hT' : TPThirdForm P (firstLTTP T L) (roundDomain ℝ)) (z : ℝ) :
    ∃ x, (∃ xs, TPAt P T (roundDomain ℝ) xs x) ∧ firstLTK T L x = z := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := hPP
  obtain ⟨lamT, γ, η, hlamT, hγ, -, hη, hT⟩ := hT'
  obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη z
  obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm hφ0
    hφ1 hform hκ hξ hP hlamT hγ hη hT (single_mem_finLotteries (mem_univ z))
    (fun x hx => (Finset.mem_singleton.1 (Finsupp.support_single_subset hx)).ge) n hn
  have hz : z ∈ (valueLaw (M.restLaw π M.joint s)
      ((firstLTTP T L).val M π (List.finRange (n + 1)) s)).support := by
    rw [hlaw]
    simp
  obtain ⟨rest, hplay, hv⟩ := firstLT_mem_support hA _ hz
  exact ⟨_, ⟨_, _, _, _, _, _, M, π, _, s, rest, hA, List.nodup_finRange _,
    List.ne_nil_of_mem (List.mem_finRange 0), hplay, rfl, rfl⟩, hv⟩

/-- **`G` is strictly increasing** (`firstLTK_lt_iff`, `firstLT_K_surj`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hPP`: the log-sum form `PPLogSumForm` of present aggregate power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `hT'`: the third form of Proposition 5 for `T' = firstLTTP T L` (`TPThirdForm`)
* `z`, `z'`: the values (implicit)
* `h`: `z < z'`

The result is `G z < G z'`. -/
theorem firstLTG_lt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ))
    (hT' : TPThirdForm P (firstLTTP T L) (roundDomain ℝ)) {z z' : ℝ} (h : z < z') :
    firstLTG P T L z < firstLTG P T L z' := by
  obtain ⟨⟨xs, hx⟩, hK⟩ := firstLTG_spec (firstLT_K_surj h2 h3 h4 h5 hIP hPP hT' z)
  obtain ⟨⟨ys, hy⟩, hK'⟩ := firstLTG_spec (firstLT_K_surj h2 h3 h4 h5 hIP hPP hT' z')
  rw [← firstLTK_lt_iff h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hx hy, hK, hK']
  exact h

/-- **the law of `T` at a product with a static model is shifted** by the value at the static
state, by (T8-S) on every trajectory.

* `T`: the object of trajectory-specific aggregate power (implicit)
* `hT8`: (T8-S) for `T`
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, robot actions, human actions
  and goals of `M₁` and of `M₂` (implicit)
* `M₁`, `M₂`: the models with one human (implicit)
* `π₁`, `π₂`: the robot's policies (implicit)
* `hA₁`, `hA₂`: `(M₁, π₁)` and `(M₂, π₂)` are admissible on the Round domain
* `hst`: `M₂` is static
* `hD`: the product `M₁.prodStatic M₂` is in the Round domain
* `s₁`: the state of `M₁`
* `t₂`: the state of `M₂`

The result is that the law of `T` at `(s₁, t₂)` is that at `s₁` shifted by `T(M₂, t₂, [])`. -/
theorem firstLT_prod_T8S (hT8 : AxiomT8S T (roundDomain ℝ)) {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₂ : St₂ → FinDist ℝ Ar₂}
    (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hA₂ : Adm (roundDomain ℝ) M₂ π₂) (hst : M₂.IsStatic)
    (hD : (roundDomain ℝ) (M₁.prodStatic M₂)) (s₁ : St₁) (t₂ : St₂) :
    valueLaw ((M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁) (M₁.prodStatic M₂).joint
        (s₁, t₂)) (T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)) =
      Finsupp.mapDomain (· + T.val M₂ π₂ [0] t₂ [])
        (valueLaw (M₁.restLaw π₁ M₁.joint s₁) (T.val M₁ π₁ [0] s₁)) := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map, prodStatic_restLaw_joint,
    FinDist.toFinsupp_map, Meas.map, Meas.map, Meas.map, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun rest hr => ?_
  exact hT8 M₁ π₁ M₂ π₂ s₁ t₂ rest hA₁ hA₂ hst hD (firstLT_support hA₁ hr)

/-- the log-sum aggregate of a profile of `n + 1` equal individual powers `y`.

* `κ`: the factor of the aggregate
* `ξ`: the rate of the aggregate
* `n`: one less than the number of humans
* `y`: the common individual power

The result is `−κ ld ∑_h 2^(−ξ y) = −κ ld (n + 1) + κ ξ y`. -/
private theorem firstLT_logSum_const (κ ξ : ℝ) (n : ℕ) (y : ℝ) :
    -κ * Real.logb 2 (((((List.finRange (n + 1)).map fun _ => y : List ℝ) : Multiset ℝ).map
      fun x => (2 : ℝ) ^ (-(ξ * x))).sum) = -κ * Real.logb 2 (n + 1) + κ * ξ * y := by
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate, List.length_finRange, nsmul_eq_mul,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow two_pos (by norm_num)]
  push_cast
  ring

/-- present aggregate power at a node of the chain model where all humans have the same
individual power.

* `κ`: the factor of the aggregate (implicit)
* `ξ`: the rate of the aggregate (implicit)
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `κ`, `ξ` (implicit), `hκ`, `hξ`, `hP`: the log-sum form of present aggregate power,
  `P = −κ ld ∑ 2^(−ξ I)` with `κ, ξ > 0`
* `n`: one less than the number of humans
* `L`: the length of the chain
* `vss`: the individual powers placed along the chain
* `js`: the goal counts at the end of the chain
* `y`: the common individual power
* `u`: the node
* `hu`: every human has individual power `y` at node `u`

The result is `P = −κ ld (n + 1) + κ ξ y` at node `u`, all humans counted. -/
private theorem firstLT_chain_pp {κ ξ : ℝ}
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    (n L : ℕ) (vss : ℕ → Fin (n + 1) → List ℝ) (js : Fin (n + 1) → ℕ) (y : ℝ) (u : ℕ)
    (hu : ∀ h, I.val (chainModel n L vss js (gacInv C)) unitPolicy h (.node u) = y) :
    P.val (chainModel n L vss js (gacInv C)) unitPolicy (List.finRange (n + 1)) (.node u) =
      -κ * Real.logb 2 (n + 1) + κ * ξ * y := by
  rw [hP _ _ ⟨_, _, _, _, _, _, _, _, _, chainModel_adm n L vss js (gacInv C),
    List.nodup_finRange _, List.ne_nil_of_mem (List.mem_finRange 0), rfl, rfl⟩, ipProfile,
    List.map_congr_left (fun h _ => hu h), firstLT_logSum_const]

/-- **`G` is shifted by the static models above `t* = −λ_T ld γ`**: for `z ≥ t*`, the lottery
model realises `δ_z` as a law of `T'` with one human; in the product with `staticModel ℝ 1 k`
the law of `T'` is shifted by `λ_T η κ ξ λ_I ld k` (`firstL_prod_law`) and that of `T` by
`T(staticModel ℝ 1 k)` (`firstLT_prod_T8S`), and the law of `T` is the image under `G` of that
of `T'` (`firstLT_law`).

* `lamI`, `lamT`: a number (implicit)
* `φ`: a function of a number (implicit)
* `κ`: the factor of the aggregate (implicit)
* `ξ`: the rate of the aggregate (implicit)
* `γ`: the discount factor (implicit)
* `η`: how strongly the times with the least power count (implicit)
* `hlamI`, `hφc`, `hφm`, `hφ0`: `0 < lamI`; `ContinuousOn φ (Set.Icc 0 1)`; `StrictMonoOn φ (Set.Icc
  0 1)`; `φ 0 = 0`
* `hφ1`, `hform`, `hκ`, `hξ`: `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI * Real.logb 2
  y`; `0 < κ`; `0 < ξ`
* `hlamT`, `hγ`, `hη`: `0 < lamT`; `0 < γ`; `0 < η`
* `hP`: `∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v → v = -κ * Real.logb 2
  (Multiset.map (fun x ↦ 2 ^ (-(ξ * x))) ms).sum`
* `hT`: `TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs ↦ -(lamT * Real.logb 2 (discSum γ
  (List.map (fun x ↦ 2 ^ (-(η * x))) xs)))`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hlamI`, `hφc`, `hφm`, `hφ0`, `hφ1`, `hform`: the form of individual
  power, `I = λ_I ld ∑_g φ(C)` with `λ_I > 0` and `φ` continuous and strictly increasing on
  `[0, 1]`, `φ 0 = 0`, `φ 1 = 1`
* `h7`: (I7-S) for `I`
* `κ`, `ξ` (implicit), `hκ`, `hξ`, `hP`: the log-sum form of present aggregate power,
  `P = −κ ld ∑ 2^(−ξ I)` with `κ, ξ > 0`
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT8`: (T8-S) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `lamT`, `γ`, `η` (implicit), `hlamT`, `hγ`, `hη`, `hT`: the third form of Proposition 5 for
  `T' = firstLTTP T L`, `T' = −λ_T ld ∑_u γ^u 2^(−η P(s_u))`, with `λ_T > 0`, `γ > 0`, `η > 0`
* `k`: the number of goals of the static model (implicit)
* `hk`: `1 ≤ k`
* `z`: the value of `T'` (implicit)
* `hz`: `−λ_T ld γ ≤ z`

The result is `G (z + λ_T η κ ξ λ_I ld k) = G z + T(staticModel ℝ 1 k)`. -/
theorem firstLTG_shift (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hT8 : AxiomT8S T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {lamT γ η : ℝ} (hlamT : 0 < lamT) (hγ : 0 < γ)
    (hη : 0 < η)
    (hT : TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : -(lamT * Real.logb 2 γ) ≤ z) :
    firstLTG P T L (z + lamT * η * (κ * ξ * (lamI * Real.logb 2 k))) =
      firstLTG P T L z + T.val (staticModel ℝ 1 k) unitPolicy [0] () [] := by
  have hIP : IPLogForm C I (roundDomain ℝ) := ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩
  obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm hφ0
    hφ1 hform hκ hξ hP hlamT hγ hη hT (single_mem_finLotteries (mem_univ z))
    (fun x hx => (Finset.mem_singleton.1 (Finsupp.support_single_subset hx)).ge) 0 (by
      rw [Nat.cast_zero, zero_add, Real.logb_one, mul_zero, sub_nonpos, neg_div,
        neg_le, le_div_iff₀ hlamT]
      linarith)
  have hfr : List.finRange (0 + 1) = [0] := by decide
  rw [hfr] at hlaw
  have hSwf : (roundDomain ℝ) (staticModel ℝ 1 k) := staticModel_wf 1 (by omega)
  have hSst := staticModel_isStatic ℝ 1 k
  have hAS : Adm (roundDomain ℝ) (staticModel ℝ 1 k) unitPolicy :=
    ⟨hSwf, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hprod := RoundModel.prodStatic_wf M (staticModel ℝ 1 k) hA.1 hSwf
  have hAp : Adm (roundDomain ℝ) (M.prodStatic (staticModel ℝ 1 k)) (RoundModel.staticPolicy π) :=
    ⟨hprod, staticPolicy_isPolicy _ hA.2⟩
  have hlawp := firstL_prod_law h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA hSwf hSst hprod
    (List.nodup_singleton 0) (List.cons_ne_nil _ _) s () (fun h _ => staticModel_goalCount ℝ 1 k h)
  rw [hlaw, Finsupp.mapDomain_single] at hlawp
  have e₁ := firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hAp (List.nodup_singleton 0)
    (List.cons_ne_nil _ _) (s := (s, ()))
  rw [hlawp, Finsupp.mapDomain_single, firstLT_prod_T8S hT8 hA hAS hSst hprod s (),
    firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hA (List.nodup_singleton 0)
      (List.cons_ne_nil _ _), hlaw, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at e₁
  exact ((Finsupp.single_left_inj one_ne_zero).1 e₁).symm

/-- the discounted sum of two values.

* `γ`: the discount factor
* `a`, `b`: the two values

The result is `discSum γ [a, b] = a + γ b`. -/
private theorem firstLT_discSum_two (γ a b : ℝ) : discSum γ [a, b] = a + γ * b := by
  simp [discSum, List.mapIdx_cons, List.mapIdx_nil]

/-- **`G` is continuous**: near each point `z₀`, `G z` is the value of `T` on a chain model with
two steps whose first entry of `P` depends continuously on `z` and whose second is fixed, so the
continuity part of (T2a) applies.

* `lamI`, `lamT`: a number (implicit)
* `φ`: a function of a number (implicit)
* `κ`: the factor of the aggregate (implicit)
* `ξ`: the rate of the aggregate (implicit)
* `γ`: the discount factor (implicit)
* `η`: how strongly the times with the least power count (implicit)
* `hlamI`, `hφc`, `hφm`, `hφ0`: `0 < lamI`; `ContinuousOn φ (Set.Icc 0 1)`; `StrictMonoOn φ (Set.Icc
  0 1)`; `φ 0 = 0`
* `hφ1`, `hform`, `hκ`, `hξ`: `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI * Real.logb 2
  y`; `0 < κ`; `0 < ξ`
* `hlamT`, `hγ`, `hγ1`, `hη`: `0 < lamT`; `0 < γ`; `γ < 1`; `0 < η`
* `hP`: `∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v → v = -κ * Real.logb 2
  (Multiset.map (fun x ↦ 2 ^ (-(ξ * x))) ms).sum`
* `hT`: `TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs ↦ -(lamT * Real.logb 2 (discSum γ
  (List.map (fun x ↦ 2 ^ (-(η * x))) xs)))`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hlamI`, `hφc`, `hφm`, `hφ0`, `hφ1`, `hform`: the form of individual
  power, `I = λ_I ld ∑_g φ(C)` with `λ_I > 0` and `φ` continuous and strictly increasing on
  `[0, 1]`, `φ 0 = 0`, `φ 1 = 1`
* `κ`, `ξ` (implicit), `hκ`, `hξ`, `hP`: the log-sum form of present aggregate power,
  `P = −κ ld ∑ 2^(−ξ I)` with `κ, ξ > 0`
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT2`: (T2a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `lamT`, `γ`, `η` (implicit), `hlamT`, `hγ`, `hγ1`, `hη`, `hT`: the third form of Proposition 5 for
  `T' = firstLTTP T L`, `T' = −λ_T ld ∑_u γ^u 2^(−η P(s_u))`, with `λ_T > 0`, `0 < γ < 1`, `η > 0`

The result is that `G` is continuous on ℝ. -/
theorem firstLTG_continuous (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y) {κ ξ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hT2 : AxiomT2a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) {lamT γ η : ℝ} (hlamT : 0 < lamT) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hη : 0 < η)
    (hT : TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))))) :
    Continuous (firstLTG P T L) := by
  have hIP : IPLogForm C I (roundDomain ℝ) := ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη (z₀ - 1)
  set e := η * κ * ξ with he
  have he0 : 0 < e := by positivity
  set A := (2 : ℝ) ^ (η * κ * Real.logb 2 ((n : ℝ) + 1)) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨j, hj⟩ : ∃ j : ℕ, γ * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + j)))) <
      (2 : ℝ) ^ (-(z₀ + 1) / lamT - η * κ * Real.logb 2 ((n : ℝ) + 1)) := by
    set M := (Real.logb 2 γ - (-(z₀ + 1) / lamT - η * κ * Real.logb 2 ((n : ℝ) + 1))) /
      (e * lamI)
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ M)
    refine ⟨K, ?_⟩
    have h1K : (2 : ℝ) ^ M < 1 + K := by linarith
    have hM : M < Real.logb 2 (1 + K) := by
      rw [← Real.logb_rpow (b := 2) (x := M) two_pos (by norm_num)]
      exact Real.logb_lt_logb one_lt_two (by positivity) h1K
    rw [← Real.rpow_logb two_pos (by norm_num) hγ, ← Real.rpow_add two_pos]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    have : (Real.logb 2 γ - (-(z₀ + 1) / lamT - η * κ * Real.logb 2 ((n : ℝ) + 1))) <
        e * lamI * Real.logb 2 (1 + K) := by
      rw [div_lt_iff₀ (by positivity)] at hM; linarith
    nlinarith
  set W := A * (γ * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + j))))) with hW
  have hW0 : 0 < W := by positivity
  have hWlt : W < (2 : ℝ) ^ (-(z₀ + 1) / lamT) := by
    calc W < A * (2 : ℝ) ^ (-(z₀ + 1) / lamT - η * κ * Real.logb 2 ((n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hj hA0
      _ = _ := by rw [hA, ← Real.rpow_add two_pos]; congr 1; ring
  have hAge : (2 : ℝ) ^ (-(z₀ - 1) / lamT) ≤ A := by
    rw [hA]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := Real.logb_neg one_lt_two hγ hγ1
    linarith
  set R : ℝ → ℝ := fun z => (2 : ℝ) ^ (-z / lamT) - W with hR
  set y : ℝ → ℝ := fun z => -Real.logb 2 (R z / A) / e with hy
  have hRpos : ∀ z, z < z₀ + 1 → 0 < R z := fun z hz => by
    have : (2 : ℝ) ^ (-(z₀ + 1) / lamT) < (2 : ℝ) ^ (-z / lamT) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right (by linarith) hlamT)
    simp only [hR]
    linarith
  have hRle : ∀ z, z₀ - 1 < z → R z ≤ A := fun z hz => by
    have : (2 : ℝ) ^ (-z / lamT) < (2 : ℝ) ^ (-(z₀ - 1) / lamT) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right (by linarith) hlamT)
    simp only [hR]
    linarith
  have hy0 : ∀ z ∈ Ioo (z₀ - 1) (z₀ + 1), 0 ≤ y z := fun z hz =>
    div_nonneg (neg_nonneg.2 (Real.logb_nonpos one_lt_two (div_pos (hRpos z hz.2) hA0).le
      ((div_le_one hA0).2 (hRle z hz.1)))) he0.le
  have hey : ∀ z ∈ Ioo (z₀ - 1) (z₀ + 1), (2 : ℝ) ^ (-(e * y z)) = R z / A := fun z hz => by
    rw [show -(e * y z) = Real.logb 2 (R z / A) by simp only [hy]; field_simp]
    exact Real.rpow_logb two_pos (by norm_num) (div_pos (hRpos z hz.2) hA0)
  have hexp : ∀ x, (2 : ℝ) ^ (-(η * (-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * x))) =
      A * (2 : ℝ) ^ (-(e * x)) := fun x => by
    rw [hA, ← Real.rpow_add two_pos]
    congr 1
    simp only [he]
    ring
  have hG : ∀ z ∈ Ioo (z₀ - 1) (z₀ + 1), TPAt P T (roundDomain ℝ)
      [-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z,
        -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * (lamI * Real.logb 2 (1 + (j : ℝ)))]
      (firstLTG P T L z) := by
    intro z hz
    obtain ⟨vss, -, hA', hplay', -, hI, hIL⟩ := chain_realised h2 h3 h4 h5 hlamI hφc hφm hφ0
      hφ1 hform n 1 (fun _ _ => y z) (fun _ _ _ => hy0 z hz) (fun _ => j)
    have hP0 := firstLT_chain_pp hP n 1 vss (fun _ => j) (y z) 0 (fun h => hI 0 one_pos h)
    have hP1' := firstLT_chain_pp hP n 1 vss (fun _ => j) (lamI * Real.logb 2 (1 + (j : ℝ))) 1
      (fun h => hIL h)
    have hseq : ppSeq P (chainModel n 1 vss (fun _ => j) (gacInv C)) unitPolicy
        (List.finRange (n + 1)) (.node 0) ((List.range 1).map fun u => .node (u + 1)) =
        [-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z,
          -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * (lamI * Real.logb 2 (1 + (j : ℝ)))] := by
      simp only [ppSeq, List.range_one, List.map_cons, List.map_nil, zero_add, hP0, hP1']
    have htp := (⟨_, _, _, _, _, _, unitPolicy, _, _, _, hA', List.nodup_finRange _,
      List.ne_nil_of_mem (List.mem_finRange 0), hplay', hseq, rfl⟩ : TPAt P T (roundDomain ℝ) _ _)
    have hK := hT _ _ (firstLTTP_tpAt.2 ⟨_, htp, rfl⟩)
    have hsum : discSum γ ([-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z,
        -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * (lamI * Real.logb 2 (1 + (j : ℝ)))].map
          fun x => (2 : ℝ) ^ (-(η * x))) = (2 : ℝ) ^ (-z / lamT) := by
      rw [List.map_cons, List.map_cons, List.map_nil, firstLT_discSum_two, hexp, hexp, hey z hz]
      simp only [hR, hW]
      field_simp
      ring
    beta_reduce at hK
    rw [hsum, Real.logb_rpow two_pos (by norm_num)] at hK
    have hz' : firstLTK T L (T.val (chainModel n 1 vss (fun _ => j) (gacInv C)) unitPolicy
        (List.finRange (n + 1)) (.node 0) ((List.range 1).map fun u => .node (u + 1))) = z := by
      rw [hK]
      field_simp
    have hGz := firstLTG_K h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 htp
    rw [hz'] at hGz
    rw [hGz]
    exact htp
  have hR' : ContinuousAt R z₀ := by
    simp only [hR]
    fun_prop (disch := norm_num)
  have hcont : ContinuousAt (fun z => -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z) z₀ := by
    have hlog : ContinuousAt (fun z => Real.logb 2 (R z / A)) z₀ :=
      (hR'.div_const A).logb (div_pos (hRpos z₀ (by linarith)) hA0).ne'
    exact continuousAt_const.add (continuousAt_const.mul (hlog.neg.div_const e))
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  have hz₀ : z₀ ∈ Ioo (z₀ - 1) (z₀ + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁, hc⟩ := hT2.2 _ _ (hG z₀ hz₀) ε hε
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.1 hcont δ₁ hδ₁
  refine ⟨min δ₂ 1, lt_min hδ₂ one_pos, fun {z} hz => ?_⟩
  have hzI : z ∈ Ioo (z₀ - 1) (z₀ + 1) := by
    have := lt_of_lt_of_le hz (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith
  have hnear : NearList δ₁
      [-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z₀,
        -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * (lamI * Real.logb 2 (1 + (j : ℝ)))]
      [-κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * y z,
        -κ * Real.logb 2 ((n : ℝ) + 1) + κ * ξ * (lamI * Real.logb 2 (1 + (j : ℝ)))] := by
    refine List.Forall₂.cons ?_ (List.Forall₂.cons (by simpa using hδ₁) List.Forall₂.nil)
    have := hc₂ (lt_of_lt_of_le hz (min_le_left _ _))
    rw [Real.dist_eq] at this
    rwa [abs_sub_comm]
  rw [Real.dist_eq]
  exact hc _ _ (hG z hzI) hnear

/-- the lottery with mass `p` at `a` and `1 − p` at `b`.

* `a`, `b`: the two values
* `p`: the mass at `a`

The result is `p δ_a + (1 − p) δ_b`. -/
noncomputable def firstLTMix (a b p : ℝ) : Meas ℝ ℝ :=
  p • Finsupp.single a 1 + (1 - p) • Finsupp.single b 1

/-- the image of a two-point lottery.

* `f`: the map
* `a`, `b`: the two values
* `p`: the mass at `a`

The result is `f_* (p δ_a + (1 − p) δ_b) = p δ_(f a) + (1 − p) δ_(f b)`. -/
theorem firstLTMix_map (f : ℝ → ℝ) (a b p : ℝ) :
    Finsupp.mapDomain f (firstLTMix a b p) = firstLTMix (f a) (f b) p := by
  simp only [firstLTMix, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

/-- a two-point lottery is a lottery on the real line.

* `a`, `b`: the two values
* `p`: the mass at `a` (implicit)
* `hp`: `p ∈ [0, 1]`

The result is `p δ_a + (1 − p) δ_b ∈ finLotteries univ`. -/
theorem firstLTMix_mem (a b : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    firstLTMix a b p ∈ finLotteries univ :=
  mix_mem_finLotteries (single_mem_finLotteries (mem_univ a))
    (single_mem_finLotteries (mem_univ b)) hp

/-- the support of a two-point lottery.

* `a`, `b`: the two values (implicit)
* `p`: the mass at `a` (implicit)
* `x`: the point (implicit)
* `hx`: `x` is in the support of `p δ_a + (1 − p) δ_b`

The result is `x = a ∨ x = b`. -/
theorem firstLTMix_supp {a b p x : ℝ} (hx : x ∈ (firstLTMix a b p).support) : x = a ∨ x = b := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h)))
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h)))

/-- raising the first value of a two-point lottery with positive mass raises the lottery.

* `a`, `a'`: the first values (implicit)
* `b`: the second value (implicit)
* `p`: the mass at the first value (implicit)
* `hp`: `0 < p`
* `h`: `a < a'`

The result is `RaisesLaw (p δ_a + (1 − p) δ_b) (p δ_(a') + (1 − p) δ_b)`. -/
theorem firstLTMix_raises {a a' b p : ℝ} (hp : 0 < p) (h : a < a') :
    RaisesLaw (firstLTMix a b p) (firstLTMix a' b p) :=
  ⟨(1 - p) • Finsupp.single b 1, p, a, a', hp, h, by rw [firstLTMix, Finsupp.smul_single_one,
    add_comm], by rw [firstLTMix, Finsupp.smul_single_one, add_comm]⟩

/-- **the image under `G` of every finite lottery is a realised law of `T`**, with the value `Ψ`
of `L`: the lottery model realises the lottery as a law of `T'` (`firstL_realise_law`), and the
law of `T` there is its image under `G` (`firstLT_law`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `hPP`: the log-sum form `PPLogSumForm` of present aggregate power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `hT'`: the third form of Proposition 5 for `T' = firstLTTP T L` (`TPThirdForm`)
* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on the real line (`finLotteries univ`)

The result is `LPAt T L (roundDomain ℝ) (G_* ℓ) (Ψ (G_* ℓ))`. -/
theorem firstLT_lpAt_G (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hL1 : AxiomL1a T L (roundDomain ℝ)) (hL2 : AxiomL2a T L (roundDomain ℝ))
    (hT' : TPThirdForm P (firstLTTP T L) (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries univ) :
    LPAt T L (roundDomain ℝ) (Finsupp.mapDomain (firstLTG P T L) ℓ)
      (firstLOfLaw T L (Finsupp.mapDomain (firstLTG P T L) ℓ)) := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := hPP
  obtain ⟨lamT, γ, η, hlamT, hγ, -, hη, hT⟩ := hT'
  obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη (-∑ x ∈ ℓ.support, |x|)
  obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm hφ0
    hφ1 hform hκ hξ hP hlamT hγ hη hT hℓ (fun x hx => by
      have := Finset.single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) hx
      linarith [neg_abs_le x]) n hn
  have hnd := List.nodup_finRange (n + 1)
  have hne : List.finRange (n + 1) ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
  have e := firstLT_law h2 h3 h4 h5 ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ hP1 hT1 hL1 hL2 hA
    hnd hne (s := s)
  rw [hlaw] at e
  have hl : LPAt T L (roundDomain ℝ) (Finsupp.mapDomain (firstLTG P T L) ℓ)
      (L.val M π (List.finRange (n + 1)) s) := ⟨_, _, _, _, _, M, π, _, s, hA, hnd, hne, e, rfl⟩
  rwa [← firstLOfLaw_eq hL1 hl] at hl

/-- **`G (z + c) = G z + κ' c` for every `z`**, `c = λ_T η κ ξ λ_I ld 2`, where `G` is affine
with slope `κ'` on `[t, ∞)`: the mixture of `δ_(G z)`, with a small mass `p`, and `δ_(G u)`,
`u = t + 1`, has a value `w ≥ t` of `Ψ` by the continuity part of (L2a); (L4-SC), with the
static model with two goals, gives the value `w + c` at the mixture of `δ_(G (z + c))` and
`δ_(G (u + c))`; (L4a) gives the same value at the mixture of `δ_(G z + κ' c)` and
`δ_(G (u + c))`, a law of `T` since `G` reaches `G z + κ' c` (intermediate value theorem); and
the raising part of (L2a) leaves no room for `G (z + c) ≠ G z + κ' c`.

* `lamI`, `lamT`: a number (implicit)
* `φ`: a function of a number (implicit)
* `κ`: the factor of the aggregate (implicit)
* `ξ`: the rate of the aggregate (implicit)
* `γ`: the discount factor (implicit)
* `η`: how strongly the times with the least power count (implicit)
* `hlamI`, `hφc`, `hφm`, `hφ0`: `0 < lamI`; `ContinuousOn φ (Set.Icc 0 1)`; `StrictMonoOn φ (Set.Icc
  0 1)`; `φ 0 = 0`
* `hφ1`, `hform`, `hκ`, `hξ`: `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI * Real.logb 2
  y`; `0 < κ`; `0 < ξ`
* `hlamT`, `hγ`, `hγ1`, `hη`: `0 < lamT`; `0 < γ`; `γ < 1`; `0 < η`
* `hP`: `∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v → v = -κ * Real.logb 2
  (Multiset.map (fun x ↦ 2 ^ (-(ξ * x))) ms).sum`
* `hT`: `TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs ↦ -(lamT * Real.logb 2 (discSum γ
  (List.map (fun x ↦ 2 ^ (-(η * x))) xs)))`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hlamI`, `hφc`, `hφm`, `hφ0`, `hφ1`, `hform`: the form of individual
  power, `I = λ_I ld ∑_g φ(C)` with `λ_I > 0` and `φ` continuous and strictly increasing on
  `[0, 1]`, `φ 0 = 0`, `φ 1 = 1`
* `h7`: (I7-S) for `I`
* `κ`, `ξ` (implicit), `hκ`, `hξ`, `hP`: the log-sum form of present aggregate power,
  `P = −κ ld ∑ 2^(−ξ I)` with `κ, ξ > 0`
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT2`: (T2a) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `hL4`: (L4a) for `L`
* `hL4sc`: (L4-SC) for `L`
* `lamT`, `γ`, `η` (implicit), `hlamT`, `hγ`, `hγ1`, `hη`, `hT`: the third form of Proposition 5 for
  `T' = firstLTTP T L`, `T' = −λ_T ld ∑_u γ^u 2^(−η P(s_u))`, with `λ_T > 0`, `0 < γ < 1`, `η > 0`
* `κ'`, `β`, `t`: the slope, the intercept and the start of the affine part (implicit)
* `haff`: `G w = κ' w + β` for every `w ≥ t`
* `z`: the point

The result is `G (z + c) = G z + κ' c`. -/
theorem firstLTG_core (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hT1 : AxiomT1a P T (roundDomain ℝ))
    (hT2 : AxiomT2a P T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) (hL4 : AxiomL4a T L (roundDomain ℝ))
    (hL4sc : AxiomL4SC L (roundDomain ℝ)) {lamT γ η : ℝ} (hlamT : 0 < lamT) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hη : 0 < η)
    (hT : TPOfSeq P (firstLTTP T L) (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    {κ' β t : ℝ} (haff : ∀ w, t ≤ w → firstLTG P T L w = κ' * w + β) (z : ℝ) :
    firstLTG P T L (z + lamT * η * (κ * ξ * (lamI * Real.logb 2 ((2 : ℕ) : ℝ)))) =
      firstLTG P T L z + κ' * (lamT * η * (κ * ξ * (lamI * Real.logb 2 ((2 : ℕ) : ℝ)))) := by
  have hIP : IPLogForm C I (roundDomain ℝ) := ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩
  have hPP : PPLogSumForm I P (roundDomain ℝ) := ⟨κ, ξ, hκ, hξ, hP⟩
  have hT' : TPThirdForm P (firstLTTP T L) (roundDomain ℝ) :=
    ⟨lamT, γ, η, hlamT, hγ, hγ1, hη, hT⟩
  have hspec : ∀ w, (∃ xs, TPAt P T (roundDomain ℝ) xs (firstLTG P T L w)) ∧
      firstLTK T L (firstLTG P T L w) = w :=
    fun w => firstLTG_spec (firstLT_K_surj h2 h3 h4 h5 hIP hPP hT' w)
  have hGsm : StrictMono (firstLTG P T L) :=
    fun _ _ h => firstLTG_lt h2 h3 h4 h5 hIP hPP hP1 hT1 hL1 hL2 hT' h
  have hGc := firstLTG_continuous h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hκ hξ hP hP1 hT1 hT2
    hL1 hL2 hlamT hγ hγ1 hη hT
  have hreal : ∀ ℓ ∈ finLotteries univ, LPAt T L (roundDomain ℝ)
      (Finsupp.mapDomain (firstLTG P T L) ℓ)
      (firstLOfLaw T L (Finsupp.mapDomain (firstLTG P T L) ℓ)) :=
    fun ℓ hℓ => firstLT_lpAt_G h2 h3 h4 h5 hIP hPP hP1 hT1 hL1 hL2 hT' hℓ
  have hpt : ∀ w, LPAt T L (roundDomain ℝ) (Finsupp.single (firstLTG P T L w) 1) w := fun w => by
    have := firstLT_lpAt h2 h3 h4 h5 hIP hP1 hT1 hL1 (hspec w).1.choose_spec
    rwa [(hspec w).2] at this
  set c := lamT * η * (κ * ξ * (lamI * Real.logb 2 ((2 : ℕ) : ℝ))) with hc
  have hc0 : 0 < c := by
    have : 0 < Real.logb 2 ((2 : ℕ) : ℝ) := Real.logb_pos one_lt_two (by norm_num)
    positivity
  have hκ' : 0 < κ' := by
    have := hGsm (lt_add_one t)
    rw [haff t le_rfl, haff (t + 1) (by linarith)] at this
    linarith
  set d := κ' * c with hd
  have hd0 : 0 < d := mul_pos hκ' hc0
  -- the mixture of `δ_(G z)` and `δ_(G u)` with a small weight `p` at `G z`
  set u := t + 1 with hu
  obtain ⟨δ, hδ, hcont⟩ := hL2.2 _ _ (hpt u) (|firstLTG P T L z| + |firstLTG P T L u|) 1 one_pos
  set p := min (δ / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hpδ : p < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hℓ := hreal _ (firstLTMix_mem z u hpI)
  rw [firstLTMix_map] at hℓ
  set w := firstLOfLaw T L (firstLTMix (firstLTG P T L z) (firstLTG P T L u) p) with hw
  have hwu : |w - u| < 1 := by
    refine hcont _ _ hℓ (fun x hx => ?_) ?_
    · rcases firstLTMix_supp hx with rfl | rfl
      · linarith [abs_nonneg (firstLTG P T L u)]
      · linarith [abs_nonneg (firstLTG P T L z)]
    · have := nearLaw_mix (single_mem_finLotteries (mem_univ (firstLTG P T L z)))
        (single_mem_finLotteries (mem_univ (firstLTG P T L u))) (α := 0) (β := p)
        ⟨le_rfl, zero_le_one⟩
        (by rw [sub_zero, abs_of_pos hp0]; exact hpδ)
      simpa only [zero_smul, sub_zero, one_smul, zero_add, firstLTMix] using this
  have hwt : t ≤ w := by
    rw [abs_lt] at hwu
    linarith
  -- (L4-SC): the static component with two goals adds `c` to `Ψ`
  have hσ : LPAt T L (roundDomain ℝ)
      (firstLTMix (firstLTG P T L (z + c)) (firstLTG P T L (u + c)) p) (w + c) := by
    obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη (-(|z| + |u|))
    obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm
      hφ0 hφ1 hform hκ hξ hP hlamT hγ hη hT (firstLTMix_mem z u hpI) (fun x hx => by
        rcases firstLTMix_supp hx with h | h <;> rw [h] <;>
          linarith [neg_abs_le z, neg_abs_le u, abs_nonneg u, abs_nonneg z]) n hn
    obtain ⟨St', Ar', Ah', Γ', M', π', s', hA', hlaw'⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc
      hφm hφ0 hφ1 hform hκ hξ hP hlamT hγ hη hT (single_mem_finLotteries (mem_univ u))
      (fun x hx => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
        linarith [neg_abs_le u, abs_nonneg z]) n hn
    have hSwf := staticModel_wf (K := ℝ) (n + 1) (show 0 < 2 by norm_num)
    have hSst := staticModel_isStatic ℝ (n + 1) 2
    have hgc : (staticModel ℝ (n + 1) 2).GoalCountIs (List.finRange (n + 1)) () 2 :=
      fun h _ => staticModel_goalCount ℝ (n + 1) 2 h
    have hnd := List.nodup_finRange (n + 1)
    have hne : List.finRange (n + 1) ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
    have hprod := RoundModel.prodStatic_wf M (staticModel ℝ (n + 1) 2) hA.1 hSwf
    have hprod' := RoundModel.prodStatic_wf M' (staticModel ℝ (n + 1) 2) hA'.1 hSwf
    have hAp : Adm (roundDomain ℝ) (M.prodStatic (staticModel ℝ (n + 1) 2))
        (RoundModel.staticPolicy π) := ⟨hprod, staticPolicy_isPolicy _ hA.2⟩
    have hAp' : Adm (roundDomain ℝ) (M'.prodStatic (staticModel ℝ (n + 1) 2))
        (RoundModel.staticPolicy π') := ⟨hprod', staticPolicy_isPolicy _ hA'.2⟩
    have hlp := firstL_prod_law h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA hSwf hSst hprod hnd hne s ()
      hgc
    have hlp' := firstL_prod_law h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA' hSwf hSst hprod' hnd hne s'
      () hgc
    rw [hlaw, firstLTMix_map, ← hc] at hlp
    rw [hlaw', Finsupp.mapDomain_single, ← hc] at hlp'
    have e₁ := firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hA hnd hne (s := s)
    rw [hlaw, firstLTMix_map] at e₁
    have e₂ := firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hAp hnd hne (s := (s, ()))
    rw [hlp, firstLTMix_map] at e₂
    have e₃ := firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hA' hnd hne (s := s')
    rw [hlaw', Finsupp.mapDomain_single] at e₃
    have e₄ := firstLT_law h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hAp' hnd hne (s := (s', ()))
    rw [hlp', Finsupp.mapDomain_single] at e₄
    have v₁ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M, π, _, s, hA, hnd, hne, e₁, rfl⟩
    have v₃ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, M', π', _, s', hA', hnd, hne, e₃, rfl⟩
    have v₄ := firstLOfLaw_eq hL1 ⟨_, _, _, _, _, _, _, _, _, hAp', hnd, hne, e₄, rfl⟩
    have hu₁ : firstLOfLaw T L (Finsupp.single (firstLTG P T L u) 1) = u := (hspec u).2
    have hu₂ : firstLOfLaw T L (Finsupp.single (firstLTG P T L (u + c)) 1) = u + c :=
      (hspec (u + c)).2
    have := hL4sc M π (staticModel ℝ (n + 1) 2) (List.finRange (n + 1)) s () M' π'
      (staticModel ℝ (n + 1) 2) (List.finRange (n + 1)) s' () 2 hA hSwf hSst hprod hnd hne hA'
      hSwf hSst hprod' hnd hne rfl hgc hgc
    have hval : L.val (M.prodStatic (staticModel ℝ (n + 1) 2)) (RoundModel.staticPolicy π)
        (List.finRange (n + 1)) (s, ()) = w + c := by
      rw [hw, v₁]
      rw [← v₃, hu₁, ← v₄, hu₂] at this
      linarith
    rw [← hval]
    exact ⟨_, _, _, _, _, _, _, _, _, hAp, hnd, hne, e₂, rfl⟩
  -- `firstLTG P T L z + d` is a value of `G`, by continuity
  obtain ⟨z'', -, hz''⟩ := intermediate_value_Icc (show z ≤ max z t + c by
      linarith [le_max_left z t]) hGc.continuousOn
    (show firstLTG P T L z + d ∈ Icc (firstLTG P T L z) (firstLTG P T L (max z t + c)) from
      ⟨by linarith, by
      rw [haff (max z t + c) (by linarith [le_max_right z t])]
      have := hGsm.monotone (le_max_left z t)
      rw [haff _ (le_max_right z t)] at this
      rw [hd]
      linarith⟩)
  have hplus := hreal _ (firstLTMix_mem z'' (u + c) hpI)
  rw [firstLTMix_map, hz''] at hplus
  set v₅ := firstLOfLaw T L (firstLTMix (firstLTG P T L z + d) (firstLTG P T L (u + c)) p) with hv₅
  have hsh₁ : Finsupp.mapDomain (· + -d)
      (firstLTMix (firstLTG P T L z + d) (firstLTG P T L (u + c)) p) =
      firstLTMix (firstLTG P T L z) (firstLTG P T L u) p := by
    rw [firstLTMix_map, haff (u + c) (by linarith), haff u (by linarith), hd]
    congr 1 <;> ring
  have hsh₂ : Finsupp.mapDomain (· + -d) (Finsupp.single (firstLTG P T L (w + c)) (1 : ℝ)) =
      Finsupp.single (firstLTG P T L w) 1 := by
    rw [Finsupp.mapDomain_single, haff (w + c) (by linarith), haff w hwt, hd]
    congr 1
    ring
  have hℓ' : LPAt T L (roundDomain ℝ)
      (Finsupp.mapDomain (· + -d)
        (firstLTMix (firstLTG P T L z + d) (firstLTG P T L (u + c)) p)) w := by
    rw [hsh₁]
    exact hℓ
  have hw' : LPAt T L (roundDomain ℝ)
      (Finsupp.mapDomain (· + -d) (Finsupp.single (firstLTG P T L (w + c)) 1)) w := by
    rw [hsh₂]
    exact hpt w
  -- (L4a): `Ψ` of the shifted mixture is `w + c`
  have h5' : v₅ = w + c := by
    rcases lt_trichotomy v₅ (w + c) with h | h | h
    · exact absurd (hL4 _ _ (-d) v₅ (w + c) w w (by linarith) hplus (hpt (w + c)) hℓ' hw' h)
        (lt_irrefl w)
    · exact h
    · exact absurd (hL4 _ _ (-d) (w + c) v₅ w w (by linarith) (hpt (w + c)) hplus hw' hℓ' h)
        (lt_irrefl w)
  -- (L2a): the two mixtures differ in one atom only
  rcases lt_trichotomy (firstLTG P T L (z + c)) (firstLTG P T L z + d) with h | h | h
  · have := hL2.1 _ _ _ _ hσ hplus (firstLTMix_raises hp0 h)
    rw [h5'] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := hL2.1 _ _ _ _ hplus hσ (firstLTMix_raises hp0 h)
    rw [h5'] at this
    exact absurd this (lt_irrefl _)

/-- **If `T' = K ∘ T` has the third form of Proposition 5, so has `T`** (ruling 112; the step
that `FirstTheoremLRound` needs without (T8-SC)): `G` is affine on `[t*, ∞)` (`firstLTG_shift`
and `shift_linear`), hence on ℝ (`firstLTG_core`), and `G 0 = 0` (the static model with one
goal), so `T = κ' T'` with `κ' > 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: the form `IPLogForm` of individual power
* `h7`: (I7-S) for `I`
* `hPP`: the log-sum form `PPLogSumForm` of present aggregate power
* `hP1`: (P1a) for `P`
* `hT1`: (T1a) for `T`
* `hT2`: (T2a) for `T`
* `hT8`: (T8-S) for `T`
* `hL1`: (L1a) for `L`
* `hL2`: (L2a) for `L`
* `hL4`: (L4a) for `L`
* `hL4sc`: (L4-SC) for `L`
* `hT'`: the third form of Proposition 5 for `T' = firstLTTP T L` (`TPThirdForm`)

The result is `TPThirdForm P T (roundDomain ℝ)`. -/
theorem firstLT_third (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hT1 : AxiomT1a P T (roundDomain ℝ)) (hT2 : AxiomT2a P T (roundDomain ℝ))
    (hT8 : AxiomT8S T (roundDomain ℝ)) (hL1 : AxiomL1a T L (roundDomain ℝ))
    (hL2 : AxiomL2a T L (roundDomain ℝ)) (hL4 : AxiomL4a T L (roundDomain ℝ))
    (hL4sc : AxiomL4SC L (roundDomain ℝ))
    (hT' : TPThirdForm P (firstLTTP T L) (roundDomain ℝ)) :
    TPThirdForm P T (roundDomain ℝ) := by
  have hGsm : StrictMono (firstLTG P T L) :=
    fun _ _ h => firstLTG_lt h2 h3 h4 h5 hIP hPP hP1 hT1 hL1 hL2 hT' h
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := id hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := id hPP
  obtain ⟨lamT, γ, η, hlamT, hγ, hγ1, hη, hT⟩ := id hT'
  have hGc := firstLTG_continuous h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hκ hξ hP hP1 hT1 hT2
    hL1 hL2 hlamT hγ hγ1 hη hT
  obtain ⟨ts, hts⟩ : ∃ ts, ts = -(lamT * Real.logb 2 γ) := ⟨_, rfl⟩
  have hsh : ∀ k : ℕ, 1 ≤ k → ∀ z, ts ≤ z →
      firstLTG P T L (z + lamT * η * (κ * ξ * (lamI * Real.logb 2 k))) =
        firstLTG P T L z + T.val (staticModel ℝ 1 k) unitPolicy [0] () [] :=
    fun k hk z hz => firstLTG_shift h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform h7 hκ hξ hP hP1 hT1
      hT8 hL1 hL2 hlamT hγ hη hT hk (by rwa [hts] at hz)
  -- on `[t*, ∞)`, `G` is affine (`shift_linear`)
  have hc0 : 0 < lamT * η * (κ * ξ * lamI) := by positivity
  obtain ⟨κ', hκ'⟩ := shift_linear (F := fun w => firstLTG P T L (w + ts) - firstLTG P T L ts)
    ((hGc.comp (continuous_id.add continuous_const)).sub continuous_const).continuousOn hc0
    (fun x hx k hk => by
      have e1 := hsh k hk (x + ts) (by linarith)
      have e2 := hsh k hk ts le_rfl
      have a1 : x + lamT * η * (κ * ξ * lamI) * Real.logb 2 k + ts =
          x + ts + lamT * η * (κ * ξ * (lamI * Real.logb 2 k)) := by ring
      have a2 : lamT * η * (κ * ξ * lamI) * Real.logb 2 k + ts =
          ts + lamT * η * (κ * ξ * (lamI * Real.logb 2 k)) := by ring
      rw [a1, a2, e1, e2]
      ring)
  have haff : ∀ w, ts ≤ w → firstLTG P T L w = κ' * w + (firstLTG P T L ts - κ' * ts) := by
    intro w hw
    have := hκ' (w - ts) (by linarith)
    simp only [sub_add_cancel] at this
    linarith
  -- `G (z + c₂) = G z + κ' c₂` everywhere (`firstLTG_core`), so `G` is affine on `ℝ`
  have hcore := firstLTG_core h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform h7 hκ hξ hP hP1 hT1 hT2
    hL1 hL2 hL4 hL4sc hlamT hγ hγ1 hη hT haff
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = lamT * η * (κ * ξ * (lamI * Real.logb 2 ((2 : ℕ) : ℝ))) :=
    ⟨_, rfl⟩
  rw [← hc₂] at hcore
  have hl2 : 0 < Real.logb 2 ((2 : ℕ) : ℝ) := Real.logb_pos one_lt_two (by norm_num)
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact mul_pos (mul_pos hlamT hη) (mul_pos (mul_pos hκ hξ) (mul_pos hlamI hl2))
  have hind : ∀ (j : ℕ) z, firstLTG P T L (z + j * c₂) = firstLTG P T L z + j * (κ' * c₂) := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih =>
      intro z
      have : z + ((j + 1 : ℕ) : ℝ) * c₂ = (z + j * c₂) + c₂ := by push_cast; ring
      rw [this, hcore, ih]
      push_cast
      ring
  have hlin : ∀ z, firstLTG P T L z = κ' * z + (firstLTG P T L ts - κ' * ts) := by
    intro z
    obtain ⟨j, hj⟩ := exists_nat_gt ((ts - z) / c₂)
    have hj' : ts ≤ z + j * c₂ := by
      rw [div_lt_iff₀ hc₂0] at hj
      linarith
    have := hind j z
    rw [haff _ hj'] at this
    linear_combination -this
  -- `G 0 = 0`: the static model with one goal
  have he1 : T.val (staticModel ℝ 1 1) unitPolicy [0] () [] = 0 := by
    have := hsh 1 le_rfl ts le_rfl
    simp only [Nat.cast_one, Real.logb_one, mul_zero, add_zero] at this
    linarith
  have hM := staticModel_wf (K := ℝ) 1 one_pos
  have hst := staticModel_isStatic ℝ 1 1
  have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
    ⟨hM, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hI : ∀ h, I.val (staticModel ℝ 1 1) unitPolicy h () = 0 := fun h => by
    rw [hform _ _ h _ hA, firstP_static_sum h2 h3 hφ0 hA hst h (), staticModel_goalCount, hφ1]
    simp
  have hPv : P.val (staticModel ℝ 1 1) unitPolicy [0] () = 0 := by
    rw [hP _ _ ⟨_, _, _, _, _, _, _, _, (), hA, List.nodup_singleton _, List.cons_ne_nil _ _, rfl,
      rfl⟩]
    simp [ipProfile, hI]
  have htp : TPAt P T (roundDomain ℝ) (ppSeq P (staticModel ℝ 1 1) unitPolicy [0] () [])
      (T.val (staticModel ℝ 1 1) unitPolicy [0] () []) :=
    ⟨_, _, _, _, _, _, _, _, (), [], hA, List.nodup_singleton _, List.cons_ne_nil _ _, rfl,
      rfl, rfl⟩
  have hKv : firstLTK T L (T.val (staticModel ℝ 1 1) unitPolicy [0] () []) = 0 := by
    rw [hT _ _ (firstLTTP_tpAt.2 ⟨_, htp, rfl⟩)]
    simp [ppSeq, hPv, discSum]
  have hG0 : firstLTG P T L 0 = 0 := by
    have := firstLTG_K h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 htp
    rw [hKv, he1] at this
    exact this
  have hβ : firstLTG P T L ts - κ' * ts = 0 := by
    have := hlin 0
    rw [hG0, mul_zero, zero_add] at this
    exact this.symm
  have hκ'0 : 0 < κ' := by
    have h1 := hGsm (lt_add_one ts)
    rw [hlin (ts + 1), hlin ts] at h1
    linarith
  refine ⟨κ' * lamT, γ, η, mul_pos hκ'0 hlamT, hγ, hγ1, hη, fun xs v hv => ?_⟩
  have e := hT _ _ (firstLTTP_tpAt.2 ⟨v, hv, rfl⟩)
  have hGK := firstLTG_K h2 h3 h4 h5 hIP hP1 hT1 hL1 hL2 hv
  rw [hlin, e] at hGK
  linear_combination hβ - hGK

end G

end SafeAgents

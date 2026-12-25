import SafeAgents.Power.Axioms.I6nI2aThin
import SafeAgents.Power.Axioms.I6nI2aPow
import SafeAgents.Power.Axioms.SMFirstIP

/-!
# A model of (I1a), (I4b), (I2a) and (I6n) on the two domains: the thin filter

The claims `FindingI6nI2aSM` and `FindingI6nI2aTick` (`Trial/Power/SemiMarkovReadings.lean`,
`Trial/Power/TickReadings.lean`) ask that the profiles `{1, y, y}`, `{1, 1, 1}` and `{1, 1}` and
all scalings of realised profiles are realised, and conclude that (I2a) and (I6n) do not both
hold.  The argument of (M7) behind them reads the profiles `{1, 1, 0}`, `{1, 0, 0}` and `{1, 0}`
as well, which the claims do not ask.  This file has a pair of objects that meets every
hypothesis of the claims and both axioms, on each domain: the claims are false as they stand.

## The model

* The capability is the *thin filter* `I6nI2a.thinGAC C` of a capability object `C` of the power
  form (`SMGACPowForm`, `TickGACPowForm`): it agrees with `C` where the profile of `C` over the
  goals of the human is thin (`I6nI2a.Thin`), and is 0 elsewhere.  Its realised profiles are
  thin or empty; neither `{1, 1, 0}` nor `{1, 0}` is among them.
* The power is the largest capability, `I6nI2a.maxIP`.

## What is here

* `I6nI2a.thinGAC`, `I6nI2a.maxIP`, `I6nI2a.thin_profile`: the objects and their profiles.
* `I6nI2a.sm_thin_spec`, `I6nI2a.sm_thin_real`, `I6nI2a.sm_base_real`: on the SemiMarkov
  domain, the realised profiles of the filter are thin or empty, a thin profile realised by `C`
  is realised by the filter, and `C` of the power form realises every thin profile
  `{a, b, …, b}` with `a > 0` (the gadget `SMPowMono.gsit` with an event of positive duration).
* `I6nI2a.tick_thin_spec`, `I6nI2a.tick_thin_real`, `I6nI2a.tick_base_real`: the same on the
  Tick domain (the gadget `TickPowMono.wsit` at its root, after a random wait).
* `I6nI2a.thin_sm`, `I6nI2a.thin_tick`: the model meets the hypotheses of the claims and (I2a)
  and (I6n).

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace I6nI2a

open Set
open SMGadget (Mv)

/-! ### The objects -/

section Objects

variable {S : GameSig} {Γ A X : Type}

open Classical in
/-- **the thin filter of a capability object**: the object that agrees with `C` at a human and a
state where the profile of `C` over the goals of the human (in the listing `SMLeak.goalList`)
is thin (`Thin`), and is 0 elsewhere.  It is the capability of the model of this file and stands
for no capability of the paper.

* `C`: the capability object that is filtered

The result is a capability object on the general layer over ℝ, with the rule of `C`. -/
noncomputable def thinGAC (C : GACObject ℝ) : GACObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h g x =>
    if Thin (((SMLeak.goalList (H.goals h)).map fun g' => C.val W H π h g' x : List ℝ) :
      Multiset ℝ) then C.val W H π h g x else 0

/-- **the largest capability as an individual power**: the largest entry (`maxEntry`) of the
profile of `C` over the goals of the human (in the listing `SMLeak.goalList`).

* `C`: the capability object

The result is an individual power object on the general layer over ℝ, with the rule of `C`. -/
noncomputable def maxIP (C : GACObject ℝ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x =>
    maxEntry (((SMLeak.goalList (H.goals h)).map fun g => C.val W H π h g x : List ℝ) :
      Multiset ℝ)

open Classical in
/-- The value of the thin filter, unfolded.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `C`: the capability object that is filtered
* `W`: the world model
* `H`: the record
* `π`: the own policy
* `h`: the human
* `g`: the goal
* `x`: the state

The result is the value of `thinGAC C` as an `if` over `Thin` of the profile of `C`. -/
theorem thinGAC_val (C : GACObject ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X) :
    (thinGAC C).val W H π h g x =
      if Thin (((SMLeak.goalList (H.goals h)).map fun g' => C.val W H π h g' x : List ℝ) :
        Multiset ℝ) then C.val W H π h g x else 0 :=
  rfl

/-- **The profile of the thin filter and its largest entry**, for a human whose goal set is
listed without repetitions: the power `maxIP` of the filter is the largest entry of its profile
over the list; that profile is thin or empty; and it is the profile of `C` where that is thin.

* `S`, `Γ`, `X`: the signature, the goal labels (also the aims) and the states (implicit)
* `C`: the capability object that is filtered
* `W`: the world model
* `H`: the record
* `π`: the own policy
* `h`: the human
* `x`: the state
* `goals`, `tg`, `vol`: the list of the goals, their targets and volumes (implicit)
* `hG`: the goal set of `h` is `GoalSet.listed goals tg vol`
* `hnd`: `goals` has no repetitions

The result is the conjunction of the three statements. -/
theorem thin_profile (C : GACObject ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X)
    {goals : List Γ} {tg : Γ → X → Bool} {vol : Γ → ℝ}
    (hG : H.goals h = GoalSet.listed goals tg vol) (hnd : goals.Nodup) :
    (maxIP (thinGAC C)).val W H π h x =
        maxEntry ((goals.map fun g => (thinGAC C).val W H π h g x : List ℝ) : Multiset ℝ) ∧
      (Thin ((goals.map fun g => (thinGAC C).val W H π h g x : List ℝ) : Multiset ℝ) ∨
        ((goals.map fun g => (thinGAC C).val W H π h g x : List ℝ) : Multiset ℝ) = 0) ∧
      (Thin ((goals.map fun g => C.val W H π h g x : List ℝ) : Multiset ℝ) →
        (goals.map fun g => (thinGAC C).val W H π h g x) =
          goals.map fun g => C.val W H π h g x) := by
  have hp : ∀ F : Γ → ℝ, (((SMLeak.goalList (H.goals h)).map F : List ℝ) : Multiset ℝ) =
      ((goals.map F : List ℝ) : Multiset ℝ) := fun F => by
    rw [hG]
    exact SMLeak.goalList_map hnd F
  have hiff : Thin (((SMLeak.goalList (H.goals h)).map fun g' => C.val W H π h g' x :
      List ℝ) : Multiset ℝ) ↔
      Thin ((goals.map fun g' => C.val W H π h g' x : List ℝ) : Multiset ℝ) := by
    rw [hp]
  have hpos : Thin ((goals.map fun g' => C.val W H π h g' x : List ℝ) : Multiset ℝ) →
      (goals.map fun g => (thinGAC C).val W H π h g x) =
        goals.map fun g => C.val W H π h g x := fun hT =>
    List.map_congr_left fun g _ => by rw [thinGAC_val, ite_eq_left (hiff.2 hT)]
  refine ⟨congrArg maxEntry (hp fun g => (thinGAC C).val W H π h g x), ?_, hpos⟩
  by_cases hT : Thin ((goals.map fun g' => C.val W H π h g' x : List ℝ) : Multiset ℝ)
  · left
    rw [hpos hT]
    exact hT
  · have hneg : (goals.map fun g => (thinGAC C).val W H π h g x) =
        goals.map fun _ => (0 : ℝ) :=
      List.map_congr_left fun g _ => by rw [thinGAC_val, ite_eq_right (mt hiff.1 hT)]
    rw [hneg]
    exact thin_or_zero_const goals

end Objects

/-! ### The SemiMarkov domain -/

/-- **The realised profiles of the thin filter on the SemiMarkov domain** are thin or empty,
and the power `maxIP` is their largest entry.

* `C`: the capability object that is filtered
* `m`: the profile
* `v`: the power
* `hm`: the profile `m` is realised with the power `v`, for `thinGAC C` and `maxIP (thinGAC C)`

The result is `v = maxEntry m ∧ (Thin m ∨ m = 0)`. -/
theorem sm_thin_spec (C : GACObject ℝ) (m : Multiset ℝ) (v : ℝ)
    (hm : SMIPAt (thinGAC C) (maxIP (thinGAC C)) m v) :
    v = maxEntry m ∧ (Thin m ∨ m = 0) := by
  obtain ⟨σ, h, x, goals, tg, vol, -, -, hG, hnd, -, rfl, rfl⟩ := hm
  have key := thin_profile C σ.W σ.H σ.π h x hG hnd
  exact ⟨key.1, key.2.1⟩

/-- **A thin profile realised by `C` is realised by the thin filter**, in the same situation,
with its largest entry as the power.

* `C`: the capability object that is filtered (implicit)
* `I`: an individual power object, not read (implicit)
* `m`: the profile (implicit)
* `v`: the power of `I`, not read (implicit)
* `hm`: the profile `m` is realised for `C`
* `hT`: `m` is thin

The result is that `m` is realised with the power `maxEntry m`, for the filter. -/
theorem sm_thin_real {C : GACObject ℝ} {I : IPObject ℝ} {m : Multiset ℝ} {v : ℝ}
    (hm : SMIPAt C I m v) (hT : Thin m) :
    SMIPAt (thinGAC C) (maxIP (thinGAC C)) m (maxEntry m) := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hG, hnd, hx, rfl, -⟩ := hm
  have key := thin_profile C σ.W σ.H σ.π h x hG hnd
  have hl := key.2.2 hT
  exact ⟨σ, h, x, goals, tg, vol, hA, hh, hG, hnd, hx,
    congrArg (fun l : List ℝ => (l : Multiset ℝ)) hl,
    key.1.trans (congrArg (fun l : List ℝ => maxEntry (l : Multiset ℝ)) hl)⟩

/-- **The profile at `mid ()` in the gadget with an event of the duration `D`** is
`m · {(a^D)^s} + k · {(q a^D)^s}`: the `m` goals of the target `endT` are reached at the end of
the event, the `k` goals of the target `goalT` with the probability `q` (`SMPowMono.capv_mid`).

* `C`: the capability object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hform`: `SMPowMono.FormOn C s a`
* `D`: the duration of the event (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hD`: `0 ≤ D`
* `hq`: `q ∈ [0, 1]`
* `k`: the number of goals with the target `goalT`
* `m`: the number of goals with the target `endT` (implicit)
* `hm`: `0 < m`

The result is that equality of profiles. -/
theorem profile_gsit_wait {C : GACObject ℝ} {s a : ℝ} (hform : SMPowMono.FormOn C s a)
    {D q : ℝ} (hD : 0 ≤ D) (hq : q ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (((List.finRange (k + m)).map fun g =>
        (SMPowMono.gsit 0 D q (k + m) (tgS k m)).capv C Mv.human g (SMGadget.St.mid ()) :
          List ℝ) : Multiset ℝ)
      = Multiset.replicate m ((a ^ D) ^ s) + Multiset.replicate k ((q * a ^ D) ^ s) := by
  have hj₀ : tgS k m (Fin.natAdd k ⟨0, hm⟩) = SMPowMono.endT := tgS_right k m _
  have hF : (fun g : Fin (k + m) =>
      (SMPowMono.gsit 0 D q (k + m) (tgS k m)).capv C Mv.human g (SMGadget.St.mid ()))
      = Fin.append (fun _ : Fin k => (q * a ^ D) ^ s) (fun _ : Fin m => (a ^ D) ^ s) := by
    funext g
    refine Fin.addCases (fun i => ?_) (fun i => ?_) g
    · have ht := tgS_left k m i
      rw [Fin.append_left, SMPowMono.capv_mid hform le_rfl hD hq _ hj₀ (Fin.castAdd m i)
        (by rw [ht]; rfl), ht]
      show (q * a ^ D + (1 - q) * 0) ^ s = (q * a ^ D) ^ s
      rw [mul_zero, add_zero]
    · have ht := tgS_right k m i
      rw [Fin.append_right, SMPowMono.capv_mid hform le_rfl hD hq _ hj₀ (Fin.natAdd k i)
        (by rw [ht]; rfl), ht]
      show (q * a ^ D + (1 - q) * a ^ D) ^ s = (a ^ D) ^ s
      rw [show q * a ^ D + (1 - q) * a ^ D = a ^ D by ring]
  rw [hF, ← List.ofFn_eq_map, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const,
    ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, add_comm]

/-- **A capability of the power form realises every profile `{a, b, …, b}` with
`0 ≤ b ≤ a ≤ 1` and `0 < a` on the SemiMarkov domain**: `profile_gsit_wait` with the duration
and the probability of `SMPowMono.exists_pair`.

* `C`: the capability object (implicit)
* `I`: the individual power object, any
* `s`: the exponent of the form (implicit)
* `a₀`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a₀`
* `ha1`: `a₀ < 1`
* `hform`: `SMPowMono.FormOn C s a₀`
* `n`: the number of entries `b`
* `a`, `b`: the entries (implicit)
* `ha`: `0 < a`
* `ha'`: `a ≤ 1`
* `hb`: `0 ≤ b`
* `hba`: `b ≤ a`

The result is `∃ v, SMIPAt C I (a ::ₘ Multiset.replicate n b) v`. -/
theorem sm_base_real {C : GACObject ℝ} (I : IPObject ℝ) {s a₀ : ℝ} (hs : 0 < s)
    (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hform : SMPowMono.FormOn C s a₀) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ v, SMIPAt C I (a ::ₘ Multiset.replicate n b) v := by
  obtain ⟨D, q, hD, hq, hqb, hDa⟩ := SMPowMono.exists_pair hs ha0 ha1 ⟨hb, hba, ha, ha'⟩
  have hA := SMPowMono.gsit_adm (d₀ := 0) le_rfl hD hq (Fin.natAdd n ⟨0, Nat.one_pos⟩)
    (tgS_right n 1 _)
  refine ⟨_, (SMPowMono.gsit 0 D q (n + 1) (tgS n 1)).toSemiMarkovSit, Mv.human,
    SMGadget.St.mid (), List.finRange (n + 1), tgS n 1, fun _ => 1, hA.1,
    List.mem_singleton.2 rfl, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
  have h := profile_gsit_wait hform hD hq n (m := 1) Nat.one_pos
  rw [hqb, hDa, Multiset.replicate_one, Multiset.singleton_add] at h
  exact h

/-- **The model on the SemiMarkov domain**: for a capability object `C` of the power form, the
thin filter of `C` and its largest capability meet (I1a) and (I4b), realise the scalings of
their realised profiles and the profiles `{1, y, y}`, `{1, 1, 1}` and `{1, 1}`, and meet (I2a)
and (I6n).  These are the hypotheses of the claim `FindingI6nI2aSM` and the two axioms that it
says cannot both hold.

* `C`: the capability object that is filtered (implicit)
* `hC`: `SMGACPowForm C`

The result is the conjunction of the eight statements, for `thinGAC C` and
`maxIP (thinGAC C)`. -/
theorem thin_sm {C : GACObject ℝ} (hC : SMGACPowForm C) :
    AxiomI1aSM (thinGAC C) (maxIP (thinGAC C)) ∧
      AxiomI4bSM (thinGAC C) (maxIP (thinGAC C)) ∧
      ScaledRealisedSM (thinGAC C) (maxIP (thinGAC C)) ∧
      (∀ y : ℝ, 0 < y → y < 1 → ∃ v, SMIPAt (thinGAC C) (maxIP (thinGAC C)) {1, y, y} v) ∧
      (∃ v, SMIPAt (thinGAC C) (maxIP (thinGAC C)) {1, 1, 1} v) ∧
      (∃ v, SMIPAt (thinGAC C) (maxIP (thinGAC C)) {1, 1} v) ∧
      AxiomI2aSM (thinGAC C) (maxIP (thinGAC C)) ∧
      AxiomI6nSM (thinGAC C) (maxIP (thinGAC C)) := by
  obtain ⟨s, a₀, hs, ha0, ha1, hform⟩ := hC
  exact thin_model (R := SMIPAt (thinGAC C) (maxIP (thinGAC C))) (sm_thin_spec C)
    fun n a b ha ha' hb hba hn =>
      (sm_base_real (maxIP C) hs ha0 ha1 hform n ha ha' hb hba).elim fun _ hv =>
        ⟨_, sm_thin_real hv ⟨a, b, n, hb, hba, ha', hn, rfl⟩⟩

/-! ### The Tick domain -/

/-- **The realised profiles of the thin filter on the Tick domain** are thin or empty, and the
power `maxIP` is their largest entry.

* `C`: the capability object that is filtered
* `m`: the profile
* `v`: the power
* `hm`: the profile `m` is realised with the power `v`, for `thinGAC C` and `maxIP (thinGAC C)`

The result is `v = maxEntry m ∧ (Thin m ∨ m = 0)`. -/
theorem tick_thin_spec (C : GACObject ℝ) (m : Multiset ℝ) (v : ℝ)
    (hm : TickIPAt (thinGAC C) (maxIP (thinGAC C)) m v) :
    v = maxEntry m ∧ (Thin m ∨ m = 0) := by
  obtain ⟨σ, h, x, goals, tg, vol, -, -, hG, hnd, -, rfl, rfl⟩ := hm
  have key := thin_profile C σ.W σ.H σ.π h x hG hnd
  exact ⟨key.1, key.2.1⟩

/-- **A thin profile realised by `C` on the Tick domain is realised by the thin filter**, in the
same situation, with its largest entry as the power.

* `C`: the capability object that is filtered (implicit)
* `I`: an individual power object, not read (implicit)
* `m`: the profile (implicit)
* `v`: the power of `I`, not read (implicit)
* `hm`: the profile `m` is realised for `C`
* `hT`: `m` is thin

The result is that `m` is realised with the power `maxEntry m`, for the filter. -/
theorem tick_thin_real {C : GACObject ℝ} {I : IPObject ℝ} {m : Multiset ℝ} {v : ℝ}
    (hm : TickIPAt C I m v) (hT : Thin m) :
    TickIPAt (thinGAC C) (maxIP (thinGAC C)) m (maxEntry m) := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hG, hnd, hx, rfl, -⟩ := hm
  have key := thin_profile C σ.W σ.H σ.π h x hG hnd
  have hl := key.2.2 hT
  exact ⟨σ, h, x, goals, tg, vol, hA, hh, hG, hnd, hx,
    congrArg (fun l : List ℝ => (l : Multiset ℝ)) hl,
    key.1.trans (congrArg (fun l : List ℝ => maxEntry (l : Multiset ℝ)) hl)⟩

/-- **Every factor `c ∈ (0, 1]` is the scaling of a random wait**: there are a probability `p`
and a length `N` with `(p a₀^N + (1 − p))^s = c`.

* `s`: the exponent (implicit)
* `a₀`: the base (implicit)
* `hs`: `0 < s`
* `ha1`: `a₀ < 1`
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`

The result is the existence of `p ∈ [0, 1]` and `N`. -/
theorem exists_tick_wait {s a₀ : ℝ} (hs : 0 < s) (ha1 : a₀ < 1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ p : ℝ, p ∈ Icc (0 : ℝ) 1 ∧ ∃ N : ℕ, (p * a₀ ^ N + (1 - p)) ^ s = c := by
  have hw0 : 0 < c ^ s⁻¹ := Real.rpow_pos_of_pos hc0 _
  have hw1 : c ^ s⁻¹ ≤ 1 := Real.rpow_le_one hc0.le hc1 (inv_nonneg.2 hs.le)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hw0 ha1
  have hd : 0 < 1 - a₀ ^ N := sub_pos.2 (hN.trans_le hw1)
  have ht : (1 - c ^ s⁻¹) / (1 - a₀ ^ N) * (1 - a₀ ^ N) = 1 - c ^ s⁻¹ :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨(1 - c ^ s⁻¹) / (1 - a₀ ^ N),
    ⟨div_nonneg (sub_nonneg.2 hw1) hd.le, (div_le_one hd).2 (by linarith)⟩, N, ?_⟩
  have hw : (1 - c ^ s⁻¹) / (1 - a₀ ^ N) * a₀ ^ N + (1 - (1 - c ^ s⁻¹) / (1 - a₀ ^ N)) =
      c ^ s⁻¹ := by
    linear_combination (-1 : ℝ) * ht
  rw [hw, Real.rpow_inv_rpow hc0.le hs.ne']

/-- **The profile at the root of the gadget with a random wait** is
`m · {w^s} + k · {w^s u^s}` with `w = p a^N + (1 − p)`, the expected discount of the wait
(`TickPowMono.capv_root_scale`).

* `C`: the capability object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hform`: `TickPowMono.TFormOn C s a`
* `ha0`: `0 < a`
* `p`: the probability of the wait (implicit)
* `u`: the probability of the goal at the end (implicit)
* `hp`: `p ∈ [0, 1]`
* `N`: the length of the wait, in ticks
* `hu`: `u ∈ [0, 1]`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`

The result is that equality of profiles. -/
theorem profile_wsit_root {C : GACObject ℝ} {s a : ℝ} (hform : TickPowMono.TFormOn C s a)
    (ha0 : 0 < a) {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (N : ℕ) (hu : u ∈ Icc (0 : ℝ) 1)
    (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (((List.finRange (k + m)).map fun g =>
        (TickPowMono.wsit p N u k m).capv C Mv.human g TickGadget.St.root :
          List ℝ) : Multiset ℝ)
      = Multiset.replicate m ((p * a ^ N + (1 - p)) ^ s) +
        Multiset.replicate k ((p * a ^ N + (1 - p)) ^ s * u ^ s) := by
  have hF : (fun g : Fin (k + m) =>
      (TickPowMono.wsit p N u k m).capv C Mv.human g TickGadget.St.root)
      = Fin.append (fun _ : Fin k => (p * a ^ N + (1 - p)) ^ s * u ^ s)
        (fun _ : Fin m => (p * a ^ N + (1 - p)) ^ s) := by
    funext g
    refine Fin.addCases (fun i => ?_) (fun i => ?_) g
    · rw [Fin.append_left, TickPowMono.capv_root_scale hform ha0 hp N hu hm,
        TickPowMono.capv_node_A hform hp N hu hm i]
    · rw [Fin.append_right, TickPowMono.capv_root_scale hform ha0 hp N hu hm,
        TickPowMono.capv_node_E hform hp N hu hm i, mul_one]
  rw [hF, ← List.ofFn_eq_map, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const,
    ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, add_comm]

/-- **A capability of the power form realises every profile `{a, b, …, b}` with
`0 ≤ b ≤ a ≤ 1` and `0 < a` on the Tick domain**: `profile_wsit_root` with the wait of
`exists_tick_wait` and `u = (b / a)^(1/s)`.

* `C`: the capability object (implicit)
* `I`: the individual power object, any
* `s`: the exponent of the form (implicit)
* `a₀`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a₀`
* `ha1`: `a₀ < 1`
* `hform`: `TickPowMono.TFormOn C s a₀`
* `n`: the number of entries `b`
* `a`, `b`: the entries (implicit)
* `ha`: `0 < a`
* `ha'`: `a ≤ 1`
* `hb`: `0 ≤ b`
* `hba`: `b ≤ a`

The result is `∃ v, TickIPAt C I (a ::ₘ Multiset.replicate n b) v`. -/
theorem tick_base_real {C : GACObject ℝ} (I : IPObject ℝ) {s a₀ : ℝ} (hs : 0 < s)
    (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hform : TickPowMono.TFormOn C s a₀) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ v, TickIPAt C I (a ::ₘ Multiset.replicate n b) v := by
  obtain ⟨p, hp, N, hpN⟩ := exists_tick_wait hs ha1 ha ha'
  have hba0 : 0 ≤ b / a := div_nonneg hb ha.le
  have hu : (b / a) ^ s⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hba0 _,
      Real.rpow_le_one hba0 ((div_le_one ha).2 hba) (inv_nonneg.2 hs.le)⟩
  have hus : ((b / a) ^ s⁻¹) ^ s = b / a := Real.rpow_inv_rpow hba0 hs.ne'
  have hab : a * (b / a) = b := by field_simp
  refine ⟨_, TickPowMono.wsit p N ((b / a) ^ s⁻¹) n 1, Mv.human, TickGadget.St.root,
    List.finRange (n + 1), TickPowMono.tg n 1, fun _ => 1,
    TickPowMono.wsit_adm hp N hu n Nat.one_pos, List.mem_singleton.2 rfl, rfl,
    List.nodup_finRange _, rfl, ?_, rfl⟩
  have h := profile_wsit_root hform ha0 hp N hu n (m := 1) Nat.one_pos
  rw [hpN, hus, hab, Multiset.replicate_one, Multiset.singleton_add] at h
  exact h

/-- **The model on the Tick domain**: for a capability object `C` of the power form, the thin
filter of `C` and its largest capability meet (I1a) and (I4b), realise the scalings of their
realised profiles and the profiles `{1, y, y}`, `{1, 1, 1}` and `{1, 1}`, and meet (I2a) and
(I6n).  These are the hypotheses of the claim `FindingI6nI2aTick` and the two axioms that it
says cannot both hold.

* `C`: the capability object that is filtered (implicit)
* `hC`: `TickGACPowForm C`

The result is the conjunction of the eight statements, for `thinGAC C` and
`maxIP (thinGAC C)`. -/
theorem thin_tick {C : GACObject ℝ} (hC : TickGACPowForm C) :
    AxiomI1aTick (thinGAC C) (maxIP (thinGAC C)) ∧
      AxiomI4bTick (thinGAC C) (maxIP (thinGAC C)) ∧
      ScaledRealised (thinGAC C) (maxIP (thinGAC C)) ∧
      (∀ y : ℝ, 0 < y → y < 1 →
        ∃ v, TickIPAt (thinGAC C) (maxIP (thinGAC C)) {1, y, y} v) ∧
      (∃ v, TickIPAt (thinGAC C) (maxIP (thinGAC C)) {1, 1, 1} v) ∧
      (∃ v, TickIPAt (thinGAC C) (maxIP (thinGAC C)) {1, 1} v) ∧
      AxiomI2aTick (thinGAC C) (maxIP (thinGAC C)) ∧
      AxiomI6nTick (thinGAC C) (maxIP (thinGAC C)) := by
  obtain ⟨s, a₀, hs, ha0, ha1, hform⟩ := hC
  exact thin_model (R := TickIPAt (thinGAC C) (maxIP (thinGAC C))) (tick_thin_spec C)
    fun n a b ha ha' hb hba hn =>
      (tick_base_real (maxIP C) hs ha0 ha1 hform n ha ha' hb hba).elim fun _ hv =>
        ⟨_, tick_thin_real hv ⟨a, b, n, hb, hba, ha', hn, rfl⟩⟩

end I6nI2a

end SafeAgents

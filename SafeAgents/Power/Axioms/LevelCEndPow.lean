import SafeAgents.Power.Axioms.SMFirstGAC
import SafeAgents.Power.Axioms.TickFirstGAC
import SafeAgents.Power.Axioms.LevelCRt

/-!
# The forms of the level C under the selection axioms, with the steps read at the end of the event

The first theorems of the level C with the steps read at the end of the event
(`smFirstTheoremGACEnd`, `tickFirstTheoremGACEnd`) give the step (i) of the arguments by hand for
the selection axioms (`notes/phase-a-level-c-selection.md`, Sections 3 and 7): under (C1c),
(C2a), (C3-t), (C4-t) and (C5a), read on the steps at the end of the event, there is `a ∈ (0, 1)`
with `C = G(D)` at every start state of every admissible situation, `D = E a^(τ_g − t)` the mean
discount of the hitting time (`smDisc`, `tickDisc`) and `G q = lawCap C (mixLaw q 0)` the
capability of a hit now with the probability `q`, continuous and strictly increasing on `[0, 1]`,
`G 0 = 0`, `G 1 = 1` (`sm_capv_eq`, `tick_capv_eq`).  The rest of each argument is here, with the
selection axioms entered as their instances on the gadgets of
`SafeAgents/Power/Axioms/SMGadgets.lean` and `SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`:

* (CD-t) on the timed part: a sure wait of duration `d` before a hit now with the probability `u`
  gives `G(a^d u) = φ(d) G(u)`, so `G` is multiplicative on `[0, 1]` and `G u = u^s`
  (`pow_of_mul`, by `lemmaM`): `sm_powForm`.
* (CF-t): a risk `1 − p` of failure before the goal gives `G(p) = p`: `sm_idForm`, `tick_idForm`.
* (CD-tr) on the Tick domain: a wait of law `q` gives `G(m(q) u) = φ(q) G(u)` with
  `m(q) = 1 − q (1 − a) ∈ [a, 1]`, so `G` is multiplicative on `[a, 1] × [0, 1]`, then on
  `[0, 1]` (`mul_extend`): `tick_powForm_rand`.
* (CR-t): a sure wait multiplies `D` by `a^d` and a risk by `p` (`smDisc_sureWait`,
  `smDisc_failRisk`, `tickDisc_sureWait`, `tickDisc_failRisk`, by the split of the law of the
  hitting time in `SafeAgents/Power/Axioms/LevelCRt.lean`), and `G` is injective: `sm_crt`,
  `tick_crt`.

The relations of the selection axioms (`Trial/Power/LevelCSelection.lean`) read the next start
state by `nextLaw`, not at the end of the event.  Here the difference does not matter: the gadget
lemmas (`sm_nextLaw_root_one`, `sm_nextLaw_mid`, `tick_nextLaw_root`, `tick_nextLaw_node_zero`,
`tick_nextLaw_node_succ`, `randSpec_nextLaw_root`) read `nextLaw` in gadgets whose events all end
at start states, where the two readings agree; and the factors of a wait and of a risk on `D` hold
with `nextLaw` in every admissible situation.

The claims that these lemmas prove mention trial names (the selection axioms and the forms), so
they and their proofs stay in `Trial/Power/LevelCEnd.lean`.  No classical hypothesis is used.
-/

namespace SafeAgents

open Set

namespace LevelCEndPow

/-! ### Multiplicative maps of `[0, 1]` -/

/-- **A map multiplicative on `[a, 1] × [0, 1]` is multiplicative on `[0, 1] × [0, 1]`**, for
`0 < a < 1` and `G 0 = 0`: each `v ∈ (0, 1]` lies in some `[a^n, 1]`, and `v = a (v / a)` with
`v / a` in `[a^(n − 1), 1]`, by induction on `n`.

* `v`: a number
* `G`: the map (implicit)
* `a`: the lower end of the first interval (implicit)
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hG0`: `G 0 = 0`
* `hmul`: `G (v u) = G v G u` for `v ∈ [a, 1]` and `u ∈ [0, 1]`

The result is `G (v u) = G v G u` for all `v, u ∈ [0, 1]`. -/
theorem mul_extend {G : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hG0 : G 0 = 0)
    (hmul : ∀ v ∈ Icc a 1, ∀ u ∈ Icc (0 : ℝ) 1, G (v * u) = G v * G u) :
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, G (v * u) = G v * G u := by
  have ha : a ∈ Icc a 1 := ⟨le_rfl, ha1.le⟩
  have hP : ∀ n : ℕ, ∀ v ∈ Icc (a ^ n) 1, ∀ u ∈ Icc (0 : ℝ) 1, G (v * u) = G v * G u := by
    intro n
    induction n with
    | zero =>
      intro v hv u hu
      rw [pow_zero] at hv
      exact hmul v ⟨by linarith [hv.1], hv.2⟩ u hu
    | succ n ih =>
      intro v hv u hu
      by_cases hva : a ≤ v
      · exact hmul v ⟨hva, hv.2⟩ u hu
      · have hva' := not_le.1 hva
        have hv' : v = a * (v / a) := by field_simp
        have hw1 : v / a ≤ 1 := by rw [div_le_one ha0]; exact hva'.le
        have hwn : a ^ n ≤ v / a := by
          rw [le_div_iff₀ ha0, ← pow_succ]; exact hv.1
        have hw0 : 0 ≤ v / a := le_trans (pow_nonneg ha0.le n) hwn
        have hwu : v / a * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hw0 hu.1,
          (mul_le_mul_of_nonneg_right hw1 hu.1).trans (by rw [one_mul]; exact hu.2)⟩
        rw [hv', mul_assoc, hmul a ha _ hwu, ih _ ⟨hwn, hw1⟩ u hu, hmul a ha _ ⟨hw0, hw1⟩,
          mul_assoc]
  intro v hv u hu
  rcases hv.1.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, hG0, zero_mul]
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos ha1
    exact hP n v ⟨hn.le, hv.2⟩ u hu

/-- **A continuous, strictly increasing and multiplicative map of `[0, 1]` with `G 0 = 0` and
`G 1 = 1` is a power**, by `lemmaM` with `b = 1`.

* `G`: the map (implicit)
* `hc`: `G` is continuous on `[0, 1]`
* `hm`: `G` is strictly increasing on `[0, 1]`
* `h0`: `G 0 = 0`
* `h1`: `G 1 = 1`
* `hmul`: `G (v u) = G v G u` for all `v, u ∈ [0, 1]`

The result is some `s > 0` with `G u = u ^ s` for every `u ∈ [0, 1]`. -/
theorem pow_of_mul {G : ℝ → ℝ} (hc : ContinuousOn G (Icc 0 1)) (hm : StrictMonoOn G (Icc 0 1))
    (h0 : G 0 = 0) (h1 : G 1 = 1)
    (hmul : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, G (v * u) = G v * G u) :
    ∃ s : ℝ, 0 < s ∧ ∀ u ∈ Icc (0 : ℝ) 1, G u = u ^ s := by
  obtain ⟨ζ, hζ, hH⟩ := lemmaM (H := G) (b := 1) one_pos hc hm h0 fun q hq t ht => by
    rw [h1, mul_one, mul_one, hmul q hq t ht]
  exact ⟨ζ, hζ, fun u hu => by rw [hH u hu, h1, one_mul, div_one]⟩

/-! ### Charged points -/

/-- **A law under which the indicator of the points other than `x` has the mean 0 charges `x`
only**, for a law whose weights are not negative.

* `y`: a point
* `α`: the points (implicit)
* `[DecidableEq α]`: a decidable equality on them
* `d`: the law (implicit)
* `hd`: the weights of `d` are not negative
* `x`: the point (implicit)
* `h`: the mean of `y ↦ if y = x then 0 else 1` under `d` is 0

The result is that every point that `d` charges is `x`. -/
theorem charges_eq_of_expect {α : Type} [DecidableEq α] {d : FinDist ℝ α} (hd : d.NonNeg)
    {x : α} (h : (d.expect fun y => if y = x then (0 : ℝ) else 1) = 0) :
    ∀ y, d.Charges y → y = x := by
  intro y hy
  have := (levelCEnd_expect_eq_zero_iff hd (fun a _ => by split_ifs <;> norm_num)).1 h y hy
  by_contra hne
  simp [hne] at this

/-! ### The timed part -/

/-- **the mean discount of the hitting time with the factor `a` per unit of time**, on the timed
part of the SemiMarkov domain: `E a^(τ_g − t(x))`, with `a^k` read as `Real.rpow a k` and as 0
where the goal is not hit.  It is the expression inside the power forms of the level C on the
timed part (`SMGACPowForm`, `Trial/Power/SemiMarkovReadings.lean`).

* `a`: the factor per unit of time
* `σ`: the timed situation over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def smDisc (a : ℝ) (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : ℝ :=
  (σ.hitTimeLaw h g x).expect fun o => match o with
    | some k => Real.rpow a k
    | none => 0

section SM

open SMFirstGAC SMGadget

/-- **`smDisc` at a law `mixLaw q t`**: a hit at the time `t` with the probability `q` gives
`q a^t`.

* `a`: the factor per unit of time
* `σ`: the timed situation (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `q`: the probability of the hit (implicit)
* `t`: the time of the hit (implicit)
* `hL`: the law of the hitting time of `g` from `x` is `mixLaw q t`

The result is `smDisc a σ h g x = q * a ^ t`. -/
theorem smDisc_of_mixLaw (a : ℝ) {σ : TimedSit ℝ} {h : σ.S.M} {g : σ.Γ} {x : σ.X} {q t : ℝ}
    (hL : (σ.hitTimeLaw h g x).toFinsupp = mixLaw q t) : smDisc a σ h g x = q * a ^ t := by
  rw [smDisc, ← FinDist.expect_toFinsupp, hL, Meas.expect]
  simp only [smul_eq_mul]
  rw [mixLaw_sum]
  simp only [mul_zero, add_zero]
  rfl

/-- **Mixture, as a capability**, on the timed part: in a gadget whose first event has the
duration 0, the capability at `root` is that of a hit now with the probability
`∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.d j)))`, for an inverse `e` of
`q ↦ lawCap C (mixLaw q 0)` on `[0, 1]`.  As `SMFirstGAC.mixture`, by (C4-t) at the duration 0,
without applying `e` at the end.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget (implicit)
* `hs`: `s` meets the laws of a specification
* `hd₀`: the first event has the duration 0
* `hK`: the capability of each law `mixLaw (s.q j) (s.d j)` lies in `[0, 1]`

The result is the equality of the capability at `root` with that of the hit now. -/
theorem sm_mixture_cap {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h4 : AxiomC4tSMEnd C) {e : ℝ → ℝ}
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    {ι : Type} [Fintype ι] [DecidableEq ι] {s : Spec ι} (hs : s.WF) (hd₀ : s.d₀ = 0)
    (hK : ∀ j, lawCap C (mixLaw (s.q j) (s.d j)) ∈ Icc (0 : ℝ) 1) :
    (sit s).capv C Mv.human Gl.main St.root =
      lawCap C (mixLaw (∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.d j)))) 0) := by
  let u : ι → ℝ := fun j => e (lawCap C (mixLaw (s.q j) (s.d j)))
  let s' : Spec ι := ⟨0, s.p, fun _ => 0, u⟩
  have hs' : s'.WF := ⟨le_rfl, hs.p_nonneg, hs.p_sum, fun _ => le_rfl,
    fun j => (hge _ (hK j)).1.1, fun j => (hge _ (hK j)).1.2⟩
  have hmid : ∀ j, (sit s').capv C Mv.human Gl.main (St.mid j) =
      (sit s).capv C Mv.human Gl.main (St.mid j) := by
    intro j
    rw [capv_mid h1 hs', capv_mid h1 hs]
    exact (hge _ (hK j)).2
  have st := step_root C hs
  have st' := step_root C hs'
  simp only [hmid] at st'
  rw [hd₀] at st
  have heq := h4 0 _ _ _ st st'
  have hL : (∑ j, (Finsupp.single (some ((0 : ℝ) + 0)) (s.p j * u j) +
      Finsupp.single none (s.p j * (1 - u j))) : Meas ℝ (Option ℝ)) =
      mixLaw (∑ j, s.p j * u j) 0 := by
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, mixLaw,
      add_zero]
    congr 2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs.p_sum]
  rw [heq]
  exact capv_eq_lawCap h1 (sit_adm hs') (isGoal _) rfl ((hitTimeLaw_root s' _).trans hL)

/-- **Every law of a hitting time has the capability of a hit now**, on the timed part: of the hit
with the probability `∑ w e(lawCap C (mixLaw 1 k))` over the hits at the times `k` of the law.
As `SMFirstGAC.decomp`, with `sm_mixture_cap`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `hK`: the capability of `mixLaw q t` lies in `[0, 1]` for `q ∈ [0, 1]` and `t ≥ 0`
* `L`: the law (implicit)
* `hP`: `L` is a probability
* `ht`: its hit times are not negative

The result is `lawCap C L = lawCap C (mixLaw (L.sum fun o w => w * o.elim 0 fun k =>
e (lawCap C (mixLaw 1 k))) 0)`. -/
theorem sm_lawCap_decomp {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C)
    (h4 : AxiomC4tSMEnd C) {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (hK : ∀ q t, q ∈ Icc (0 : ℝ) 1 → 0 ≤ t → lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1)
    {L : Meas ℝ (Option ℝ)} (hP : Meas.IsProb L) (ht : ∀ k : ℝ, some k ∈ L.support → 0 ≤ k) :
    lawCap C L = lawCap C (mixLaw
      (L.sum fun o w => w * o.elim 0 fun k => e (lawCap C (mixLaw 1 k))) 0) := by
  classical
  let s : Spec L.support :=
    ⟨0, fun o => L o.1, fun o => o.1.getD 0, fun o => if o.1.isSome then 1 else 0⟩
  have hd : ∀ o : L.support, 0 ≤ s.d o := by
    rintro ⟨_ | k, ho⟩
    · exact le_rfl
    · exact ht k ho
  have hq : ∀ o : L.support, s.q o ∈ Icc (0 : ℝ) 1 := by
    intro o
    by_cases h : o.1.isSome <;> simp [s, h]
  have hs : s.WF := ⟨le_rfl, fun o => Finsupp.le_def.1 hP.1 o.1,
    (Finset.sum_coe_sort L.support fun o => L o).trans hP.2, hd, fun o => (hq o).1,
    fun o => (hq o).2⟩
  have hL : (∑ o : L.support, (Finsupp.single (some (s.d₀ + s.d o)) (s.p o * s.q o) +
      Finsupp.single none (s.p o * (1 - s.q o)))) = L := by
    rw [Finset.sum_congr rfl fun (o : L.support) _ => (show
      Finsupp.single (some (s.d₀ + s.d o)) (s.p o * s.q o) +
        Finsupp.single none (s.p o * (1 - s.q o)) = Finsupp.single o.1 (L o.1) by
      rcases o with ⟨_ | k, ho⟩ <;> simp [s])]
    exact (Finset.sum_coe_sort L.support fun o => Finsupp.single o (L o)).trans
      (Finsupp.sum_single L)
  rw [← capv_eq_lawCap h1 (sit_adm hs) (isGoal _) rfl ((hitTimeLaw_root s _).trans hL),
    sm_mixture_cap h1 h4 hge hs rfl fun o => hK _ _ (hq o) (hd o)]
  congr 2
  refine (Finset.sum_congr rfl fun (o : L.support) _ => ?_).trans
    (Finset.sum_coe_sort L.support fun o => L o * o.elim 0 fun k => e (lawCap C (mixLaw 1 k)))
  rcases o with ⟨_ | k, ho⟩
  · simp [s, lawCap_zero h1 h2, he0]
  · simp [s]

/-- **Under the level C with the steps read at the end of the event the capability is a function
of the mean discount of the hitting time**, on the timed part: there is `a ∈ (0, 1)` with
`C(x) = G(smDisc a x)` at every start state, `G q = lawCap C (mixLaw q 0)` the capability of a hit
now with the probability `q`; and `smDisc a x ∈ [0, 1]`.  The argument of
`smFirstTheoremGACEnd`, with `G` in place of its inverse `f`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is some `a ∈ (0, 1)` such that, for every admissible timed situation `σ`, goal `g` of
a counted human `h` and start state `x`, `smDisc a σ h g x ∈ [0, 1]` and
`σ.capv C h g x = lawCap C (mixLaw (smDisc a σ h g x) 0)`. -/
theorem sm_capv_eq {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → smDisc a σ h g x ∈ Icc (0 : ℝ) 1 ∧
        σ.capv C h g x = lawCap C (mixLaw (smDisc a σ h g x) 0) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, -, hem, he0, he1, hge, heg⟩ := exists_inv_Icc (g := fun q => lawCap C (mixLaw q 0))
    (lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt)
    (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3)
  have hK : ∀ q t, q ∈ Icc (0 : ℝ) 1 → 0 ≤ t → lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1 :=
    fun q t hq ht => lawCap_mem_Icc h1 h2 h3 h5 hq ht
  have hHmem : ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 t)) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    (hge _ (hK 1 t h1m ht)).1
  have hHpos : ∀ t, 0 ≤ t → 0 < e (lawCap C (mixLaw 1 t)) := by
    intro t ht
    rw [← he0]
    refine hem h0m (hK 1 t h1m ht) ?_
    rw [← lawCap_zero h1 h2 t]
    exact lawCap_lt h1 h2 h3 h5 ht h0m h1m zero_lt_one
  have hHmul : ∀ d, 0 ≤ d → ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 (d + t))) =
      e (lawCap C (mixLaw 1 d)) * e (lawCap C (mixLaw 1 t)) := fun d hd t ht =>
    shift h1 h2 h4 he0 hge heg hK hd ht
  have hHanti : AntitoneOn (fun t => e (lawCap C (mixLaw 1 t))) (Ici 0) := by
    intro d hd d' hd' hle
    have hm := hHmul d hd (d' - d) (sub_nonneg.2 hle)
    rw [add_sub_cancel] at hm
    simp only
    rw [hm]
    exact mul_le_of_le_one_right (hHpos d hd).le (hHmem _ (sub_nonneg.2 hle)).2
  have hHpow : ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 t)) = e (lawCap C (mixLaw 1 1)) ^ t :=
    lemmaD_mul (δ := fun t => e (lawCap C (mixLaw 1 t))) hHpos (Or.inr hHanti) hHmul
  set a := e (lawCap C (mixLaw 1 1)) with ha_def
  have ha0 : 0 < a := hHpos 1 zero_le_one
  have ha1 : a < 1 := (hem (hK 1 1 h1m zero_le_one) h1m (lawCap_one_lt h1 h3 one_pos)).trans_eq he1
  refine ⟨a, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨-, -, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have hPF : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.1.gameWF _ hσ _ x).map _
  have htc : ∀ k : ℝ, (σ.hitTimeLaw h g x).Charges (some k) → 0 ≤ k := by
    intro k hk
    obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 hk
    exact levelCEnd_hitTime_nonneg σ.W (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events
      hσ (σ.target h g) x hc k hhist
  have ht : ∀ k : ℝ, some k ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ k := fun k hk =>
    htc k (FinDist.charges_of_mem_support hk)
  have hm : ((σ.hitTimeLaw h g x).toFinsupp.sum fun o w =>
      w * o.elim 0 fun k => e (lawCap C (mixLaw 1 k))) = smDisc a σ h g x := by
    rw [smDisc, ← FinDist.expect_toFinsupp, Meas.expect]
    refine Finsupp.sum_congr fun o ho => ?_
    rcases o with _ | k
    · simp
    · rw [Option.elim, hHpow k (ht k ho), smul_eq_mul]
      rfl
  refine ⟨⟨levelCEnd_expect_nonneg hPF.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hPF fun o ho => ?_).1⟩, ?_⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact Real.rpow_nonneg ha0.le k
  · rcases o with _ | k
    · exact zero_le_one
    · exact Real.rpow_le_one ha0.le ha1.le (htc k ho)
  · rw [capv_eq_lawCap h1 hA hg hx rfl,
      sm_lawCap_decomp h1 h2 h4 he0 hge hK hPF.toFinsupp ht, hm]

/-- **In the gadget `one d t q` the next start state from `root` is `mid ()`, surely**, in the
reading `TimedSit.nextLaw`.

* `y`: an element of `(SMGadget.sit (SMFirstGAC.one d t q)).X`
* `d`: the duration of the first event (implicit)
* `t`: the duration of the second event (implicit)
* `q`: the probability of the goal (implicit)
* `hs`: `one d t q` meets the laws of a specification

The result is that every state charged by the law of the next start state from `root` is
`mid ()`. -/
theorem sm_nextLaw_root_one {d t q : ℝ} (hs : (one d t q).WF) :
    ∀ y, ((sit (one d t q)).nextLaw Mv.human Gl.main St.root).Charges y → y = St.mid () := by
  have hA := sit_adm hs
  obtain ⟨-, -, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 (isGoal (one d t q)) St.root
  have hP : ((sit (one d t q)).nextLaw Mv.human Gl.main St.root).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.1.gameWF _ hσ _ _).map _
  refine charges_eq_of_expect hP.1 ?_
  rw [TimedSit.nextLaw, FinDist.expect_map, law_eq, expect_pathLaw_root]
  simp [mRoot, world]

/-- **The law of the next start state from `mid j`** in a gadget of the timed part, in the
reading `TimedSit.nextLaw`: `goal j` with the probability `s.q j`, `dead j` with `1 − s.q j`.

* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget
* `h`: the mover
* `g`: the goal
* `j`: the branch

The result is the law, as a measure on the states. -/
theorem sm_nextLaw_mid {ι : Type} [Fintype ι] [DecidableEq ι] (s : Spec ι) (h : Mv) (g : Gl)
    (j : ι) : ((sit s).nextLaw h g (St.mid j)).toFinsupp =
      Finsupp.single (St.goal j) (s.q j) + Finsupp.single (St.dead j) (1 - s.q j) := by
  rw [TimedSit.nextLaw, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_mid]
  simp [mGoal, mDead, world, Finsupp.smul_single]

/-- **A factor that depends on the duration only gives the power form**, on the timed part: if
`C(root) = φ(d) C(mid ())` in every gadget `one d 0 u` (a sure wait of duration `d` before a hit
now with the probability `u`), then `C = (smDisc a)^s` with `s > 0` at every start state.  With
`G` of `sm_capv_eq`: `G(u a^d) = φ(d) G(u)`, and `G(a^d) = φ(d)`; every `v ∈ (0, 1]` is
`a^d` for `d = log_a v ≥ 0`, so `G(v u) = G(v) G(u)` on `[0, 1]` and `G u = u^s`
(`pow_of_mul`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `φ`: the factor of a wait (implicit)
* `hφ`: for `d ≥ 0` and `u ∈ [0, 1]`, the capability at `root` of `one d 0 u` is `φ d` times
  that at `mid ()`

The result is some `s > 0` and `a ∈ (0, 1)` with `σ.capv C h g x = smDisc a σ h g x ^ s` for every
admissible timed situation `σ`, goal `g` of a counted human `h` and start state `x`. -/
theorem sm_powForm {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) {φ : ℝ → ℝ}
    (hφ : ∀ d u : ℝ, 0 ≤ d → u ∈ Icc (0 : ℝ) 1 →
      (sit (one d 0 u)).capv C Mv.human Gl.main St.root =
        φ d * (sit (one d 0 u)).capv C Mv.human Gl.main (St.mid ())) :
    ∃ s a : ℝ, 0 < s ∧ 0 < a ∧ a < 1 ∧ ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.Adm → σ.IsGoal h g → σ.start x = true → σ.capv C h g x = smDisc a σ h g x ^ s := by
  obtain ⟨a, ha0, ha1, hC⟩ := sm_capv_eq h1 h2 h3 h4 h5
  have hroot : ∀ d u : ℝ, 0 ≤ d → u ∈ Icc (0 : ℝ) 1 →
      (sit (one d 0 u)).capv C Mv.human Gl.main St.root = lawCap C (mixLaw (u * a ^ d) 0) := by
    intro d u hd hu
    have hs := one_wf hd le_rfl hu
    have hL : ((sit (one d 0 u)).hitTimeLaw Mv.human Gl.main St.root).toFinsupp =
        mixLaw u d := by
      rw [hitTimeLaw_root]
      simp [one, mixLaw]
    rw [(hC _ _ _ _ (sit_adm hs) (isGoal _) rfl).2, smDisc_of_mixLaw a hL]
  have hmid : ∀ d u : ℝ, 0 ≤ d → u ∈ Icc (0 : ℝ) 1 →
      (sit (one d 0 u)).capv C Mv.human Gl.main (St.mid ()) = lawCap C (mixLaw u 0) :=
    fun d u hd hu => capv_mid h1 (one_wf hd le_rfl hu) ()
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmul : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      lawCap C (mixLaw (v * u) 0) = lawCap C (mixLaw v 0) * lawCap C (mixLaw u 0) := by
    intro v hv u hu
    rcases hv.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, lawCap_zero h1 h2, zero_mul]
    · have hd : 0 ≤ Real.logb a v := Real.logb_nonneg_of_base_lt_one ha0 ha1 hpos hv.2
      have hav : a ^ Real.logb a v = v := Real.rpow_logb ha0 ha1.ne hpos
      have e1 := hφ _ 1 hd h1m
      have e2 := hφ _ u hd hu
      rw [hroot _ 1 hd h1m, hmid _ 1 hd h1m, lawCap_one_zero h1 h3, one_mul, mul_one, hav] at e1
      rw [hroot _ u hd hu, hmid _ u hd hu, hav, ← e1] at e2
      rw [mul_comm v u]
      exact e2
  obtain ⟨s, hs, hG⟩ := pow_of_mul (G := fun q => lawCap C (mixLaw q 0))
    (lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt)
    (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3) hmul
  refine ⟨s, a, hs, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, hc⟩ := hC σ h g x hA hg hx
  rw [hc]
  exact hG _ hm

/-- **Failure scaling gives the form with `f = id`**, on the timed part: if
`C(mid ()) = p C(goal ())` in every gadget `one 0 0 p` (a risk `1 − p` of failure before the
goal), then `C = smDisc a` at every start state.  With `G` of `sm_capv_eq`: `G(p) = p`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hF`: for `p ∈ [0, 1]`, the capability at `mid ()` of `one 0 0 p` is `p` times that at
  `goal ()`

The result is some `a ∈ (0, 1)` with `σ.capv C h g x = smDisc a σ h g x` for every admissible
timed situation `σ`, goal `g` of a counted human `h` and start state `x`. -/
theorem sm_idForm {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C)
    (hF : ∀ p ∈ Icc (0 : ℝ) 1, (sit (one 0 0 p)).capv C Mv.human Gl.main (St.mid ()) =
      p * (sit (one 0 0 p)).capv C Mv.human Gl.main (St.goal ())) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.Adm → σ.IsGoal h g → σ.start x = true → σ.capv C h g x = smDisc a σ h g x := by
  obtain ⟨a, ha0, ha1, hC⟩ := sm_capv_eq h1 h2 h3 h4 h5
  refine ⟨a, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, hc⟩ := hC σ h g x hA hg hx
  have hs := one_wf (d₀ := 0) (t := 0) le_rfl le_rfl hm
  have e := hF _ hm
  rw [capv_mid h1 hs (), capv_goal h3 hs (), mul_one] at e
  rw [hc]
  exact e

end SM

/-- **A sure wait of duration `d` multiplies `smDisc a` by `a^d`**, on the timed part, by
`TimedSit.levelCRt_sureWait` (the reading `TimedSit.nextLaw`).

* `a`: the factor per unit of time
* `ha`: `0 < a`
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only

The result is `smDisc a σ h g u = a ^ d * smDisc a σ h g v`. -/
theorem smDisc_sureWait (a : ℝ) (ha : 0 < a) (σ : TimedSit ℝ) (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℝ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v) :
    smDisc a σ h g u = a ^ d * smDisc a σ h g v := by
  rw [smDisc, σ.levelCRt_sureWait hA hg hTu hd hv, smDisc, ← FinDist.expect_const_mul]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · simp
  · show a ^ (k + d) = a ^ d * a ^ k
    rw [Real.rpow_add ha, mul_comm]

/-- **A risk `1 − p` of failure multiplies `smDisc a` by `p`**, on the timed part, by
`TimedSit.levelCRt_failRisk` (the reading `TimedSit.nextLaw`).

* `a`: the factor per unit of time
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`

The result is `smDisc a σ h g u = p * smDisc a σ h g v`. -/
theorem smDisc_failRisk (a : ℝ) (σ : TimedSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p)) :
    smDisc a σ h g u = p * smDisc a σ h g v := by
  rw [smDisc, σ.levelCRt_failRisk hA hg hTu hnt hd hz hTz hN, smDisc]
  simp


/-- **Equal factors on `smDisc` give equal capabilities**, on the timed part, under the level C
with the steps read at the end of the event: if `smDisc a` is multiplied by the same `c` from `x`
to `x₀` and from `y` to `y₀`, then `C(x) = C(y)` gives `C(x₀) = C(y₀)`, since `C = G(smDisc a)`
with `G` injective on `[0, 1]` (`sm_capv_eq`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is some `a ∈ (0, 1)` such that for all admissible timed situations `σ₁`, `σ₂`, goals
`g₁`, `g₂` of counted humans `h₁`, `h₂`, start states `x₀`, `x` of `σ₁` and `y₀`, `y` of `σ₂`
and every `c`, `smDisc a σ₁ h₁ g₁ x₀ = c * smDisc a σ₁ h₁ g₁ x`,
`smDisc a σ₂ h₂ g₂ y₀ = c * smDisc a σ₂ h₂ g₂ y` and `σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y`
give `σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀`. -/
theorem sm_crt {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ₁ : TimedSit ℝ) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₀ x : σ₁.X)
      (σ₂ : TimedSit ℝ) (h₂ : σ₂.S.M) (g₂ : σ₂.Γ) (y₀ y : σ₂.X) (c : ℝ), σ₁.Adm → σ₂.Adm →
      σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ → σ₁.start x₀ = true → σ₁.start x = true →
      σ₂.start y₀ = true → σ₂.start y = true →
      smDisc a σ₁ h₁ g₁ x₀ = c * smDisc a σ₁ h₁ g₁ x →
      smDisc a σ₂ h₂ g₂ y₀ = c * smDisc a σ₂ h₂ g₂ y →
      σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y → σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀ := by
  obtain ⟨a, ha0, ha1, hC⟩ := sm_capv_eq h1 h2 h3 h4 h5
  refine ⟨a, ha0, ha1, fun σ₁ h₁ g₁ x₀ x σ₂ h₂ g₂ y₀ y c hA₁ hA₂ hg₁ hg₂ hx₀ hx hy₀ hy hDx hDy
    hxy => ?_⟩
  obtain ⟨hmx, hcx⟩ := hC σ₁ h₁ g₁ x hA₁ hg₁ hx
  obtain ⟨hmy, hcy⟩ := hC σ₂ h₂ g₂ y hA₂ hg₂ hy
  have hinj := (show StrictMonoOn (fun q => SMFirstGAC.lawCap C (SMFirstGAC.mixLaw q 0))
    (Icc 0 1) from fun q hq q' hq' hlt =>
      SMFirstGAC.lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt).injOn
  have hD : smDisc a σ₁ h₁ g₁ x = smDisc a σ₂ h₂ g₂ y :=
    hinj hmx hmy (hcx.symm.trans (hxy.trans hcy))
  rw [(hC σ₁ h₁ g₁ x₀ hA₁ hg₁ hx₀).2, (hC σ₂ h₂ g₂ y₀ hA₂ hg₂ hy₀).2, hDx, hDy, hD]

/-! ### The Tick domain -/

/-- **the mean discount of the hitting time with the factor `a` per tick**, on the Tick domain:
`E a^(τ_g − t(x))`, with `a^k` read as `a ^ k.toNat` and as 0 where the goal is not hit.  It is
the expression inside the power forms of the level C on the Tick domain (`TickGACPowForm`,
`Trial/Power/TickReadings.lean`).

* `a`: the factor per tick
* `σ`: the situation of the Tick domain over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def tickDisc (a : ℝ) (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : ℝ :=
  (σ.hitTimeLaw h g x).expect fun o => match o with
    | some k => a ^ k.toNat
    | none => 0

/-- **The hitting times are not negative**, in an admissible situation of the Tick domain, for a
goal of a counted human (as in `tickFirstTheoremGACEnd`).

* `z`: a whole number
* `σ`: the situation of the Tick domain (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state

The result is `0 ≤ z` for every time `z` that the law of the hitting time charges. -/
theorem tick_hitTime_nonneg {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (x : σ.X) :
    ∀ z : ℤ, (σ.hitTimeLaw h g x).Charges (some z) → 0 ≤ z := by
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  intro z hz
  obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 hz
  have hk : 0 ≤ (z : ℝ) := levelCEnd_hitTime_nonneg σ.W (T := fun x => (σ.t x : ℝ))
    (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hσ (σ.target h g) x hc z
    (by rw [σ.levelCEnd_hitTime_cast h g x hist, hhist]; rfl)
  exact_mod_cast hk

/-- **`tickDisc` with integer powers**: since the hitting times are not negative, `a ^ k.toNat`
may be read as `a ^ k`, the power with an integer exponent.

* `a`: the factor per tick
* `σ`: the situation of the Tick domain (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state

The result is the equality of `tickDisc a σ h g x` with the mean of `a ^ k` (an integer power)
over the hits at the times `k`. -/
theorem tickDisc_eq_zpow (a : ℝ) {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (x : σ.X) :
    tickDisc a σ h g x = (σ.hitTimeLaw h g x).expect fun o => match o with
      | some k => a ^ k
      | none => 0 := by
  refine FinDist.expect_congr _ _ _ fun o ho hw => ?_
  rcases o with ⟨_ | k, w⟩
  · rfl
  · have hk := tick_hitTime_nonneg hA hg x k ⟨w, ho, hw⟩
    show a ^ k.toNat = a ^ k
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]

/-- **A sure wait of duration `d` multiplies `tickDisc a` by `a^d`**, on the Tick domain, by
`TickSit.levelCRt_sureWait` (the reading `TickSit.nextLaw`).

* `a`: the factor per tick
* `ha`: `0 < a`
* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`: the state with the wait and the state after it (implicit)
* `hTu`: `u` is outside the goal
* `d`: the duration of the wait, an integer (implicit)
* `hd`: the event from `u` has the duration `d`
* `hv`: the law of the next start state from `u` charges `v` only

The result is `tickDisc a σ h g u = a ^ d * tickDisc a σ h g v`, with an integer power. -/
theorem tickDisc_sureWait (a : ℝ) (ha : 0 < a) (σ : TickSit ℝ) (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {u v : σ.X} (hTu : σ.target h g u = false) {d : ℤ}
    (hd : σ.EventDuration u d) (hv : ∀ y, (σ.nextLaw h g u).Charges y → y = v) :
    tickDisc a σ h g u = a ^ d * tickDisc a σ h g v := by
  rw [tickDisc_eq_zpow a hA hg, σ.levelCRt_sureWait hA hg hTu hd hv, tickDisc_eq_zpow a hA hg,
    ← FinDist.expect_const_mul]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · simp
  · show a ^ (k + d) = a ^ d * a ^ k
    rw [zpow_add₀ ha.ne', mul_comm]

/-- **A risk `1 − p` of failure multiplies `tickDisc a` by `p`**, on the Tick domain, by
`TickSit.levelCRt_failRisk` (the reading `TickSit.nextLaw`).

* `a`: the factor per tick
* `σ`: the situation of the Tick domain over ℝ
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `u`, `v`, `z`: the state with the risk, the state reached without failure and the state of
  failure (implicit)
* `hTu`: `u` is outside the goal
* `hnt`: `u` is not terminal
* `hd`: the event from `u` has the duration 0
* `hz`: `z` is terminal
* `hTz`: `z` is outside the goal
* `p`: the probability of no failure (implicit)
* `hN`: the law of the next start state from `u` denotes `p δ_v + (1 − p) δ_z`

The result is `tickDisc a σ h g u = p * tickDisc a σ h g v`. -/
theorem tickDisc_failRisk (a : ℝ) (σ : TickSit ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {u v z : σ.X} (hTu : σ.target h g u = false)
    (hnt : σ.W.isTerminal u = false) (hd : σ.EventDuration u 0)
    (hz : σ.W.isTerminal z = true) (hTz : σ.target h g z = false) {p : ℝ}
    (hN : (σ.nextLaw h g u).toFinsupp = Finsupp.single v p + Finsupp.single z (1 - p)) :
    tickDisc a σ h g u = p * tickDisc a σ h g v := by
  rw [tickDisc, σ.levelCRt_failRisk hA hg hTu hnt hd hz hTz hN, tickDisc]
  simp

section Tick

open TickFirstGAC TickGadget
open SMGadget (Mv Gl)

/-- **`tickDisc` at a law `mixLaw q n`**: a hit at the time `n` with the probability `q` gives
`q a^n`.

* `a`: the factor per tick
* `σ`: the situation of the Tick domain (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `q`: the probability of the hit (implicit)
* `n`: the time of the hit (implicit)
* `hL`: the law of the hitting time of `g` from `x` is `mixLaw q n`

The result is `tickDisc a σ h g x = q * a ^ n`. -/
theorem tickDisc_of_mixLaw (a : ℝ) {σ : TickSit ℝ} {h : σ.S.M} {g : σ.Γ} {x : σ.X} {q : ℝ}
    {n : ℕ} (hL : (σ.hitTimeLaw h g x).toFinsupp = mixLaw q n) :
    tickDisc a σ h g x = q * a ^ n := by
  rw [tickDisc, ← FinDist.expect_toFinsupp, hL, Meas.expect]
  simp only [smul_eq_mul]
  rw [mixLaw_sum]
  simp only [mul_zero, add_zero, Int.toNat_natCast]

/-- **Mixture, as a capability**, on the Tick domain: in a gadget with chains, the capability at
`root` is that of a hit now with the probability
`∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.k j)))`, for an inverse `e` of
`q ↦ lawCap C (mixLaw q 0)` on `[0, 1]`.  As `TickFirstGAC.mixture`, by (C4-t) at the duration 0,
without applying `e` at the end.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget (implicit)
* `hs`: `s` meets the laws of a specification
* `hK`: the capability of each law `mixLaw (s.q j) (s.k j)` lies in `[0, 1]`

The result is the equality of the capability at `root` with that of the hit now. -/
theorem tick_mixture_cap {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h4 : AxiomC4tEnd C)
    {e : ℝ → ℝ} (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    {ι : Type} [Fintype ι] [DecidableEq ι] {s : Spec ι} (hs : s.WF)
    (hK : ∀ j, lawCap C (mixLaw (s.q j) (s.k j)) ∈ Icc (0 : ℝ) 1) :
    (sit s).capv C Mv.human Gl.main St.root =
      lawCap C (mixLaw (∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.k j)))) 0) := by
  let u : ι → ℝ := fun j => e (lawCap C (mixLaw (s.q j) (s.k j)))
  let s' : Spec ι := ⟨s.p, fun _ => 0, u⟩
  have hs' : s'.WF := ⟨hs.p_nonneg, hs.p_sum, fun j => (hge _ (hK j)).1.1,
    fun j => (hge _ (hK j)).1.2⟩
  have hnode : ∀ j, (sit s').capv C Mv.human Gl.main (St.node j (s'.k j)) =
      (sit s).capv C Mv.human Gl.main (St.node j (s.k j)) := by
    intro j
    rw [capv_node h1 hs', capv_node h1 hs]
    exact (hge _ (hK j)).2
  have st := step_root C hs
  have st' := step_root C hs'
  simp only [hnode] at st'
  have heq := h4 0 _ _ _ st st'
  have hL : (∑ j, (Finsupp.single (some ((0 : ℕ) : ℤ)) (s.p j * u j) +
      Finsupp.single none (s.p j * (1 - u j))) : Meas ℝ (Option ℤ)) =
      mixLaw (∑ j, s.p j * u j) 0 := by
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, mixLaw]
    congr 2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs.p_sum]
  rw [heq]
  exact capv_eq_lawCap h1 (sit_adm hs') (isGoal _) rfl ((hitTimeLaw_root s' _).trans hL)

/-- **Every law of a hitting time has the capability of a hit now**, on the Tick domain: of the
hit with the probability `∑ w e(lawCap C (mixLaw 1 z.toNat))` over the hits at the times `z` of
the law.  As `TickFirstGAC.decomp`, with `tick_mixture_cap`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `hK`: the capability of `mixLaw q n` lies in `[0, 1]` for `q ∈ [0, 1]`
* `L`: the law (implicit)
* `hP`: `L` is a probability
* `ht`: its hit times are not negative

The result is `lawCap C L = lawCap C (mixLaw (L.sum fun o w => w * o.elim 0 fun z =>
e (lawCap C (mixLaw 1 z.toNat))) 0)`. -/
theorem tick_lawCap_decomp {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h4 : AxiomC4tEnd C) {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (hK : ∀ q (n : ℕ), q ∈ Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1)
    {L : Meas ℝ (Option ℤ)} (hP : Meas.IsProb L) (ht : ∀ z : ℤ, some z ∈ L.support → 0 ≤ z) :
    lawCap C L = lawCap C (mixLaw
      (L.sum fun o w => w * o.elim 0 fun z => e (lawCap C (mixLaw 1 z.toNat))) 0) := by
  classical
  let s : Spec L.support :=
    ⟨fun o => L o.1, fun o => (o.1.getD 0).toNat, fun o => if o.1.isSome then 1 else 0⟩
  have hq : ∀ o : L.support, s.q o ∈ Icc (0 : ℝ) 1 := by
    intro o
    by_cases h : o.1.isSome <;> simp [s, h]
  have hs : s.WF := ⟨fun o => Finsupp.le_def.1 hP.1 o.1,
    (Finset.sum_coe_sort L.support fun o => L o).trans hP.2, fun o => (hq o).1,
    fun o => (hq o).2⟩
  have hL : (∑ o : L.support, (Finsupp.single (some (s.k o : ℤ)) (s.p o * s.q o) +
      Finsupp.single none (s.p o * (1 - s.q o)))) = L := by
    rw [Finset.sum_congr rfl fun (o : L.support) _ => (show
      Finsupp.single (some (s.k o : ℤ)) (s.p o * s.q o) +
        Finsupp.single none (s.p o * (1 - s.q o)) = Finsupp.single o.1 (L o.1) by
      rcases o with ⟨_ | z, ho⟩
      · simp [s]
      · simp [s, Int.toNat_of_nonneg (ht z ho)])]
    exact (Finset.sum_coe_sort L.support fun o => Finsupp.single o (L o)).trans
      (Finsupp.sum_single L)
  rw [← capv_eq_lawCap h1 (sit_adm hs) (isGoal _) rfl ((hitTimeLaw_root s _).trans hL),
    tick_mixture_cap h1 h4 hge hs fun o => hK _ _ (hq o)]
  congr 2
  refine (Finset.sum_congr rfl fun (o : L.support) _ => ?_).trans
    (Finset.sum_coe_sort L.support fun o =>
      L o * o.elim 0 fun z => e (lawCap C (mixLaw 1 z.toNat)))
  rcases o with ⟨_ | z, ho⟩
  · simp [s, lawCap_zero h1 h2, he0]
  · simp [s]

/-- **Under the level C with the steps read at the end of the event the capability is a function
of the mean discount of the hitting time**, on the Tick domain: there is `a ∈ (0, 1)` with
`C(x) = G(tickDisc a x)` at every start state, `G q = lawCap C (mixLaw q 0)` the capability of a
hit now with the probability `q`; and `tickDisc a x ∈ [0, 1]`.  The argument of
`tickFirstTheoremGACEnd`, with `G` in place of its inverse `f`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is some `a ∈ (0, 1)` such that, for every admissible situation `σ` of the Tick domain,
goal `g` of a counted human `h` and start state `x`, `tickDisc a σ h g x ∈ [0, 1]` and
`σ.capv C h g x = lawCap C (mixLaw (tickDisc a σ h g x) 0)`. -/
theorem tick_capv_eq {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → tickDisc a σ h g x ∈ Icc (0 : ℝ) 1 ∧
        σ.capv C h g x = lawCap C (mixLaw (tickDisc a σ h g x) 0) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, -, hem, he0, he1, hge, heg⟩ :=
    SMFirstGAC.exists_inv_Icc (g := fun q => lawCap C (mixLaw q 0))
      (lawCap_continuousOn h1 h2 h3 h5)
      (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 0 hq hq' hlt)
      (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3)
  have hK : ∀ q (n : ℕ), q ∈ Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1 :=
    fun q n hq => lawCap_mem_Icc h1 h2 h3 h5 hq n
  have hpow : ∀ n : ℕ, e (lawCap C (mixLaw 1 n)) = e (lawCap C (mixLaw 1 1)) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, lawCap_one_zero h1 h3, he1]
    | succ n ih => rw [shift h1 h2 h4 he0 hge heg hK n, ih, pow_succ]
  have ha0 : 0 < e (lawCap C (mixLaw 1 1)) := by
    rw [← he0]
    refine hem h0m (hK 1 1 h1m) ?_
    rw [← lawCap_zero h1 h2 1]
    exact lawCap_lt h1 h2 h3 h5 1 h0m h1m zero_lt_one
  have ha1 : e (lawCap C (mixLaw 1 1)) < 1 :=
    (hem (hK 1 1 h1m) h1m (lawCap_one_lt h1 h3)).trans_eq he1
  refine ⟨_, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hPF : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _
  have ht : ∀ z : ℤ, some z ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ z := fun z hz =>
    tick_hitTime_nonneg hA hg x z (FinDist.charges_of_mem_support hz)
  have hm : ((σ.hitTimeLaw h g x).toFinsupp.sum fun o w =>
      w * o.elim 0 fun z => e (lawCap C (mixLaw 1 z.toNat))) =
      tickDisc (e (lawCap C (mixLaw 1 1))) σ h g x := by
    rw [tickDisc, ← FinDist.expect_toFinsupp, Meas.expect]
    refine Finsupp.sum_congr fun o _ => ?_
    rcases o with _ | z
    · simp
    · rw [Option.elim, hpow z.toNat, smul_eq_mul]
  refine ⟨⟨levelCEnd_expect_nonneg hPF.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hPF fun o _ => ?_).1⟩, ?_⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact pow_nonneg ha0.le _
  · rcases o with _ | k
    · exact zero_le_one
    · exact pow_le_one₀ ha0.le ha1.le
  · rw [capv_eq_lawCap h1 hA hg hx rfl,
      tick_lawCap_decomp h1 h2 h4 he0 hge hK hPF.toFinsupp ht, hm]

/-- **Equal factors on `tickDisc` give equal capabilities**, on the Tick domain, under the level C
with the steps read at the end of the event: as `sm_crt`, with `tick_capv_eq`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is some `a ∈ (0, 1)` such that for all admissible situations `σ₁`, `σ₂` of the Tick
domain, goals `g₁`, `g₂` of counted humans `h₁`, `h₂`, start states `x₀`, `x` of `σ₁` and `y₀`,
`y` of `σ₂` and every `c`, `tickDisc a σ₁ h₁ g₁ x₀ = c * tickDisc a σ₁ h₁ g₁ x`,
`tickDisc a σ₂ h₂ g₂ y₀ = c * tickDisc a σ₂ h₂ g₂ y` and `σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y`
give `σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀`. -/
theorem tick_crt {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ₁ : TickSit ℝ) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₀ x : σ₁.X)
      (σ₂ : TickSit ℝ) (h₂ : σ₂.S.M) (g₂ : σ₂.Γ) (y₀ y : σ₂.X) (c : ℝ), σ₁.Adm → σ₂.Adm →
      σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ → σ₁.start x₀ = true → σ₁.start x = true →
      σ₂.start y₀ = true → σ₂.start y = true →
      tickDisc a σ₁ h₁ g₁ x₀ = c * tickDisc a σ₁ h₁ g₁ x →
      tickDisc a σ₂ h₂ g₂ y₀ = c * tickDisc a σ₂ h₂ g₂ y →
      σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y → σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀ := by
  obtain ⟨a, ha0, ha1, hC⟩ := tick_capv_eq h1 h2 h3 h4 h5
  refine ⟨a, ha0, ha1, fun σ₁ h₁ g₁ x₀ x σ₂ h₂ g₂ y₀ y c hA₁ hA₂ hg₁ hg₂ hx₀ hx hy₀ hy hDx hDy
    hxy => ?_⟩
  obtain ⟨hmx, hcx⟩ := hC σ₁ h₁ g₁ x hA₁ hg₁ hx
  obtain ⟨hmy, hcy⟩ := hC σ₂ h₂ g₂ y hA₂ hg₂ hy
  have hinj := (show StrictMonoOn (fun q => lawCap C (mixLaw q 0)) (Icc 0 1) from
    fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 0 hq hq' hlt).injOn
  have hD : tickDisc a σ₁ h₁ g₁ x = tickDisc a σ₂ h₂ g₂ y :=
    hinj hmx hmy (hcx.symm.trans (hxy.trans hcy))
  rw [(hC σ₁ h₁ g₁ x₀ hA₁ hg₁ hx₀).2, (hC σ₂ h₂ g₂ y₀ hA₂ hg₂ hy₀).2, hDx, hDy, hD]

/-- **The law of the next start state from `root`** in a gadget with chains, in the reading
`TickSit.nextLaw`: `node j (s.k j)` with the probability `s.p j`.

* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget
* `h`: the mover
* `g`: the goal

The result is the law, as a measure on the states. -/
theorem tick_nextLaw_root {ι : Type} [Fintype ι] [DecidableEq ι] (s : Spec ι) (h : Mv)
    (g : Gl) : ((sit s).nextLaw h g St.root).toFinsupp =
      ∑ j, Finsupp.single (St.node j (s.k j)) (s.p j) := by
  rw [TickSit.nextLaw, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mRoot, sit, world, Finsupp.smul_single]

/-- **The law of the next start state from `node j 0`** in a gadget with chains, in the reading
`TickSit.nextLaw`: `goal j` with the probability `s.q j`, `dead j` with `1 − s.q j`.

* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget
* `h`: the mover
* `g`: the goal
* `j`: the branch

The result is the law, as a measure on the states. -/
theorem tick_nextLaw_node_zero {ι : Type} [Fintype ι] [DecidableEq ι] (s : Spec ι) (h : Mv)
    (g : Gl) (j : ι) : ((sit s).nextLaw h g (St.node j 0)).toFinsupp =
      Finsupp.single (St.goal j) (s.q j) + Finsupp.single (St.dead j) (1 - s.q j) := by
  rw [TickSit.nextLaw, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLawFrom_node]
  simp [chain, mGoal, mDead, sit, world, Finsupp.smul_single]

/-- **The next start state from `node j (n + 1)` is `node j n`, surely**, in a gadget with chains,
in the reading `TickSit.nextLaw`.

* `y`: an element of `(TickGadget.sit s).X`
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification of the gadget (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch
* `n`: the index of the state after the step

The result is that every state charged by the law of the next start state from `node j (n + 1)`
is `node j n`. -/
theorem tick_nextLaw_node_succ {ι : Type} [Fintype ι] [DecidableEq ι] {s : Spec ι} (hs : s.WF)
    (j : ι) (n : ℕ) : ∀ y, ((sit s).nextLaw Mv.human Gl.main (St.node j (n + 1))).Charges y →
      y = St.node j n := by
  have hA := sit_adm hs
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA (isGoal s) (St.node j (n + 1))
  have hP : ((sit s).nextLaw Mv.human Gl.main (St.node j (n + 1))).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ _).map _
  refine charges_eq_of_expect hP.1 ?_
  rw [TickSit.nextLaw, FinDist.expect_map, law_eq, expect_pathLawFrom_node]
  simp [chain, mStep, sit, world]

/-- **the gadget of a wait of law `q` before a hit now with the probability `u`**: two branches;
`true` with the probability `q` and a chain of length 1, `false` with the probability `1 − q` and
a chain of length 0; each ends in the goal with the probability `u`.  At `root` it is a wait of
law `q` before `node false 0`, with `w = node true 1` and `x' = node true 0`.

* `q`: the probability of the wait of one tick
* `u`: the probability of the goal at the end of each chain

The result is the specification, with the branches `Bool`. -/
def randSpec (q u : ℝ) : Spec Bool :=
  ⟨fun b => if b then q else 1 - q, fun b => if b then 1 else 0, fun _ => u⟩

/-- **`randSpec q u` meets the laws of a specification**, for probabilities `q` and `u`.

* `q`: the probability of the wait (implicit)
* `u`: the probability of the goal (implicit)
* `hq`: `q ∈ [0, 1]`
* `hu`: `u ∈ [0, 1]`

The result is `(randSpec q u).WF`. -/
theorem randSpec_wf {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (randSpec q u).WF :=
  ⟨fun b => by cases b <;> simp [randSpec, hq.1, hq.2], by simp [randSpec], fun _ => hu.1,
    fun _ => hu.2⟩

/-- **The law of the next start state from `root` in `randSpec q u`**, in the reading
`TickSit.nextLaw`: `node true 1` with the probability `q`, `node false 0` with `1 − q`.

* `q`: the probability of the wait
* `u`: the probability of the goal

The result is the law, as a measure on the states. -/
theorem randSpec_nextLaw_root (q u : ℝ) :
    ((sit (randSpec q u)).nextLaw Mv.human Gl.main St.root).toFinsupp =
      Finsupp.single (St.node true 1) q + Finsupp.single (St.node false 0) (1 - q) := by
  rw [tick_nextLaw_root, Fintype.sum_bool]
  simp [randSpec]

/-- **`tickDisc` at `root` of `randSpec q u`**: `u q a + u (1 − q) = u (1 − q (1 − a))`.

* `a`: the factor per tick
* `q`: the probability of the wait
* `u`: the probability of the goal

The result is `tickDisc a (sit (randSpec q u)) human main root = u * (1 - q * (1 - a))`. -/
theorem tickDisc_randSpec_root (a q u : ℝ) :
    tickDisc a (sit (randSpec q u)) Mv.human Gl.main St.root = u * (1 - q * (1 - a)) := by
  rw [tickDisc, ← FinDist.expect_toFinsupp, hitTimeLaw_root, Fintype.sum_bool, Meas.expect_add,
    Meas.expect_add, Meas.expect_add, levelCRt_meas_expect_single, levelCRt_meas_expect_single,
    levelCRt_meas_expect_single, levelCRt_meas_expect_single]
  simp [randSpec]
  ring

/-- **Failure scaling gives the form with `f = id`**, on the Tick domain: if
`C(node () 0) = p C(goal ())` in every gadget `one p` (a risk `1 − p` of failure before the goal),
then `C = tickDisc a` at every start state.  With `G` of `tick_capv_eq`: `G(p) = p`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hF`: for `p ∈ [0, 1]`, the capability at `node () 0` of `one p` is `p` times that at
  `goal ()`

The result is some `a ∈ (0, 1)` with `σ.capv C h g x = tickDisc a σ h g x` for every admissible
situation `σ` of the Tick domain, goal `g` of a counted human `h` and start state `x`. -/
theorem tick_idForm {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C)
    (hF : ∀ p ∈ Icc (0 : ℝ) 1, (sit (one p)).capv C Mv.human Gl.main (St.node () 0) =
      p * (sit (one p)).capv C Mv.human Gl.main (St.goal ())) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.Adm → σ.IsGoal h g → σ.start x = true → σ.capv C h g x = tickDisc a σ h g x := by
  obtain ⟨a, ha0, ha1, hC⟩ := tick_capv_eq h1 h2 h3 h4 h5
  refine ⟨a, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, hc⟩ := hC σ h g x hA hg hx
  have e := hF _ hm
  rw [capv_node_one h1 hm, capv_goal h3 (one_wf hm), mul_one] at e
  rw [hc]
  exact e

/-- **A factor that depends on the law of a random wait only gives the power form**, on the Tick
domain: if `C(root) = φ(q) C(node false 0)` in every gadget `randSpec q u`, then
`C = (tickDisc a)^s` with `s > 0` at every start state.  With `G` of `tick_capv_eq`:
`G(u m(q)) = φ(q) G(u)` with `m(q) = 1 − q (1 − a)`, and `G(m(q)) = φ(q)`; `m` maps `[0, 1]` onto
`[a, 1]`, so `G(v u) = G(v) G(u)` for `v ∈ [a, 1]`, then on `[0, 1]` (`mul_extend`), and
`G u = u^s` (`pow_of_mul`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `φ`: the factor of a wait of law `q` (implicit)
* `hφ`: for `q, u ∈ [0, 1]`, the capability at `root` of `randSpec q u` is `φ q` times that at
  `node false 0`

The result is some `s > 0` and `a ∈ (0, 1)` with `σ.capv C h g x = tickDisc a σ h g x ^ s` for
every admissible situation `σ` of the Tick domain, goal `g` of a counted human `h` and start
state `x`. -/
theorem tick_powForm_rand {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) {φ : ℝ → ℝ}
    (hφ : ∀ q u : ℝ, q ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      (sit (randSpec q u)).capv C Mv.human Gl.main St.root =
        φ q * (sit (randSpec q u)).capv C Mv.human Gl.main (St.node false 0)) :
    ∃ s a : ℝ, 0 < s ∧ 0 < a ∧ a < 1 ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.Adm → σ.IsGoal h g → σ.start x = true → σ.capv C h g x = tickDisc a σ h g x ^ s := by
  obtain ⟨a, ha0, ha1, hC⟩ := tick_capv_eq h1 h2 h3 h4 h5
  have hroot : ∀ q u, q ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      (sit (randSpec q u)).capv C Mv.human Gl.main St.root =
        lawCap C (mixLaw (u * (1 - q * (1 - a))) 0) := by
    intro q u hq hu
    rw [(hC _ _ _ _ (sit_adm (randSpec_wf hq hu)) (isGoal _) rfl).2, tickDisc_randSpec_root]
  have hnode : ∀ q u, q ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      (sit (randSpec q u)).capv C Mv.human Gl.main (St.node false 0) =
        lawCap C (mixLaw u 0) :=
    fun q u hq hu => capv_node h1 (randSpec_wf hq hu) false 0
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hmulA : ∀ v ∈ Icc a 1, ∀ u ∈ Icc (0 : ℝ) 1,
      lawCap C (mixLaw (v * u) 0) = lawCap C (mixLaw v 0) * lawCap C (mixLaw u 0) := by
    intro v hv u hu
    have hq : (1 - v) / (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hv.2) h1a.le,
      (div_le_one h1a).2 (by linarith [hv.1])⟩
    have hm : 1 - (1 - v) / (1 - a) * (1 - a) = v := by
      rw [div_mul_cancel₀ _ h1a.ne']
      ring
    have e1 := hφ _ 1 hq h1m
    have e2 := hφ _ u hq hu
    rw [hroot _ 1 hq h1m, hnode _ 1 hq h1m, lawCap_one_zero h1 h3, one_mul, mul_one, hm] at e1
    rw [hroot _ u hq hu, hnode _ u hq hu, hm, ← e1, mul_comm u v] at e2
    exact e2
  have hmul := mul_extend (G := fun q => lawCap C (mixLaw q 0)) ha0 ha1 (lawCap_zero h1 h2 0)
    hmulA
  obtain ⟨s, hs, hG⟩ := pow_of_mul (G := fun q => lawCap C (mixLaw q 0))
    (lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 0 hq hq' hlt)
    (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3) hmul
  refine ⟨s, a, hs, ha0, ha1, fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, hc⟩ := hC σ h g x hA hg hx
  rw [hc]
  exact hG _ hm

end Tick

end LevelCEndPow

end SafeAgents

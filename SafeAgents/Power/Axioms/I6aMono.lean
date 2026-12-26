import SafeAgents.Power.Axioms.I6aMonoGadget

/-!
# (I6a) with an increasing inner function gives a power, under the level C alone (Tick domain)

On the Tick domain, the level C with the steps read at the end of the event ((C1c), (C2a), (C3-t),
(C4-t), (C5a)) gives `C = G (E a^τ)` at the start states, with `G` continuous and strictly
increasing on `[0, 1]`, `G 0 = 0`, `G 1 = 1` (`LevelCEndPow.tick_capv_eq`); `G` need not be a power
(`not_tickFirstTheoremGACPowEnd`).  This file proves that the sum form (A-I) with `f` strictly
increasing on `[0, 1]` and (I6a) still force `f` to be a power (`I6aMono.power_of_levelC`), with
no selection axiom of the level C ((CD-t), (CD-tr)) and no hypothesis of realisation.

The argument of `TickPowMono.lean` scales a profile by a wait before its state, which scales every
capability alike only where `G` is a power.  But (I6a) (`AxiomI6aTick`) asks of its two states
`x₁`, `x₂` only that every capability at `x₁` is `γ` times that at `x₂`.  In the gadget with a
side branch (`I6aMono.sspec`), `x₂ = node none 0` has the profile `k · {x} + m · {1}`, and
`x₁ = root`, which does not lead to `x₂`, has the profile `k · {c x} + m · {c}` for any
`c ∈ (0, 1)`: with `e` the inverse of `G`, the ends that `root` reaches have the mean discount
`w = e c`, and they are in the goal with the probability `e (c x) / e c` (`capv_root_A`,
`capv_root_E`, `capv_side_A`, `capv_side_E`).

* `I6aMono.FormOn`: the form `C = G (tickDisc a)`, a device of the proof.
* `I6aMono.step_lt`: (I6a) on two such gadgets keeps the strict order of `k f(x) + m f(1)` under
  the scaling by `c`.
* `I6aMono.mul_of_step`, `I6aMono.mul_of_i6a`: the rational comparisons (`TickPowMono.ratio_eq`)
  give `f (c x) = f c / f 1 · f x` for every `c ∈ (0, 1)`.
* `I6aMono.power_of_i6a`, `I6aMono.power_of_levelC`: F3 (`SMPowMono.power_of_mul`) gives the power.
-/

namespace SafeAgents

namespace I6aMono

open Set
open SMGadget (Mv)
open TickGadget (St)

/-- **the capability is a function of the mean discount of the hitting time** (a device of the
proof): `C = G (E a^τ)` at every start state of every admissible situation of the Tick domain,
for the goals of the counted humans.  The level C with the steps read at the end of the event
gives it (`LevelCEndPow.tick_capv_eq`); `TickGACPowForm` is the case `G q = q ^ s`.

* `C`: the capability object
* `G`: the function of the mean discount
* `a`: the factor per tick

The result is the proposition. -/
def FormOn (C : GACObject ℝ) (G : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x)

section Gadget

variable {C : GACObject ℝ} {G : ℝ → ℝ} {a : ℝ}

/-- The capability of a goal with the target `tA` at the end of the side branch is `G u`.

* `C`: the capability object (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `p`, `r`, `u`: the probabilities of the specification (implicit)
* `hp`, `hr`, `hu`: they lie in `[0, 1]`
* `n`: the length of the wait
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is `G u`. -/
theorem capv_side_A (hform : FormOn C G a) {p r u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m)
    (i : Fin k) :
    (gsit (sspec p n r u) k m).capv C Mv.human (Fin.castAdd m i) (St.node none 0) = G u := by
  rw [hform _ _ _ _ (gsit_adm (sspec_wf hp n hr hu) k hm)
    (gsit_isGoal _ k m (Fin.castAdd m i)) rfl, disc_node_A]
  rfl

/-- The capability of a goal with the target `tE` at the end of the side branch is `G 1`.

* `C`: the capability object (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `p`, `r`, `u`: the probabilities of the specification (implicit)
* `hp`, `hr`, `hu`: they lie in `[0, 1]`
* `n`: the length of the wait
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is `G 1`. -/
theorem capv_side_E (hform : FormOn C G a) {p r u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m)
    (i : Fin m) :
    (gsit (sspec p n r u) k m).capv C Mv.human (Fin.natAdd k i) (St.node none 0) = G 1 := by
  rw [hform _ _ _ _ (gsit_adm (sspec_wf hp n hr hu) k hm)
    (gsit_isGoal _ k m (Fin.natAdd k i)) rfl, disc_node_E]

/-- The capability of a goal with the target `tA` at `root` is `G ((p a^n + (1 − p)) r)`.

* `C`: the capability object (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `p`, `r`, `u`: the probabilities of the specification (implicit)
* `hp`, `hr`, `hu`: they lie in `[0, 1]`
* `n`: the length of the wait
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is `G ((p * a ^ n + (1 - p)) * r)`. -/
theorem capv_root_A (hform : FormOn C G a) {p r u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m)
    (i : Fin k) :
    (gsit (sspec p n r u) k m).capv C Mv.human (Fin.castAdd m i) St.root =
      G ((p * a ^ n + (1 - p)) * r) := by
  rw [hform _ _ _ _ (gsit_adm (sspec_wf hp n hr hu) k hm)
    (gsit_isGoal _ k m (Fin.castAdd m i)) rfl, disc_root_A, sum_sspec_A]

/-- The capability of a goal with the target `tE` at `root` is `G (p a^n + (1 − p))`.

* `C`: the capability object (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `p`, `r`, `u`: the probabilities of the specification (implicit)
* `hp`, `hr`, `hu`: they lie in `[0, 1]`
* `n`: the length of the wait
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is `G (p * a ^ n + (1 - p))`. -/
theorem capv_root_E (hform : FormOn C G a) {p r u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m)
    (i : Fin m) :
    (gsit (sspec p n r u) k m).capv C Mv.human (Fin.natAdd k i) St.root =
      G (p * a ^ n + (1 - p)) := by
  rw [hform _ _ _ _ (gsit_adm (sspec_wf hp n hr hu) k hm)
    (gsit_isGoal _ k m (Fin.natAdd k i)) rfl, disc_root_E, sum_sspec_E]

/-- **`root` has the profile of the side branch scaled by `c`**, where the specification is
chosen for it: `G (p a^n + (1 − p)) = c` and `G ((p a^n + (1 − p)) r) = c G u`.

* `C`: the capability object (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `hG1`: `G 1 = 1`
* `p`, `r`, `u`: the probabilities of the specification (implicit)
* `hp`, `hr`, `hu`: they lie in `[0, 1]`
* `n`: the length of the wait
* `c`: the factor (implicit)
* `hc`: `G (p * a ^ n + (1 - p)) = c`
* `hsc`: `G ((p * a ^ n + (1 - p)) * r) = c * G u`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `g`: the goal

The result is that the capability of `g` at `root` is `c` times that at `node none 0`. -/
theorem capv_root_scale (hform : FormOn C G a) (hG1 : G 1 = 1) {p r u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hc : G (p * a ^ n + (1 - p)) = c) (hsc : G ((p * a ^ n + (1 - p)) * r) = c * G u) (k : ℕ)
    {m : ℕ} (hm : 0 < m) (g : Fin (k + m)) :
    (gsit (sspec p n r u) k m).capv C Mv.human g St.root =
      c * (gsit (sspec p n r u) k m).capv C Mv.human g (St.node none 0) := by
  refine Fin.addCases (motive := fun g => (gsit (sspec p n r u) k m).capv C Mv.human g St.root =
      c * (gsit (sspec p n r u) k m).capv C Mv.human g (St.node none 0))
    (fun i => ?_) (fun i => ?_) g
  · rw [capv_root_A hform hp n hr hu k hm, capv_side_A hform hp n hr hu k hm, hsc]
  · rw [capv_root_E hform hp n hr hu k hm, capv_side_E hform hp n hr hu k hm, hc, hG1, mul_one]

end Gadget

/-- **(I6a) on the gadgets with a side branch**: the strict order of the sums `k f(G u) + m f(1)`
at `node none 0` is kept at `root`, where every entry is scaled by `c`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `hG1`: `G 1 = 1`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait (implicit)
* `c`: the factor (implicit)
* `hc0`, `hc1`: `0 < c < 1`
* `hc`: `G (p * a ^ n + (1 - p)) = c`
* `r`, `u`, `r'`, `u'`: the probabilities of the goal in the two gadgets (implicit)
* `hr`, `hu`, `hr'`, `hu'`: they lie in `[0, 1]`
* `hGu`, `hGu'`: `G u` and `G u'` lie in `[0, 1]`
* `hsc`, `hsc'`: `G ((p * a ^ n + (1 - p)) * r) = c * G u`, and the same for `r'`, `u'`
* `k`, `m`, `k'`, `m'`: the numbers of goals of the two gadgets (implicit)
* `hm`, `hm'`: `0 < m`, `0 < m'`
* `hlt`: the strict order at `node none 0`

The result is the strict order of the scaled sums. -/
theorem step_lt {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}
    (hform : FormOn C G a) (hG1 : G 1 = 1) (hsum : TickIPSumForm C I f F)
    (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc : G (p * a ^ n + (1 - p)) = c)
    {r u r' u' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (hGu : G u ∈ Icc (0 : ℝ) 1)
    (hGu' : G u' ∈ Icc (0 : ℝ) 1) (hsc : G ((p * a ^ n + (1 - p)) * r) = c * G u)
    (hsc' : G ((p * a ^ n + (1 - p)) * r') = c * G u') {k m k' m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') (hlt : k * f (G u) + m * f 1 < k' * f (G u') + m' * f 1) :
    k * f (c * G u) + m * f c < k' * f (c * G u') + m' * f c := by
  have hf0 := hsum.2.1
  have hFm := hsum.2.2.2.1
  have hf1 : 0 < f 1 := SMPowMono.f_pos hfm hf0 one_pos le_rfl
  have hfc : 0 < f c := SMPowMono.f_pos hfm hf0 hc0 hc1.le
  have hcm : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → c * v ∈ Icc (0 : ℝ) 1 := fun hv =>
    SMPowMono.mul_mem_Icc hc0 hc1.le hv
  have hnode : ∀ {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ}
      (hm : 0 < m), (gsit (sspec p n r u) k m).ipv I Mv.human (St.node none 0) =
        F (k * f (G u) + m * f 1) := by
    intro r u hr hu k m hm
    rw [ipv_gsit hsum (gsit_adm (sspec_wf hp n hr hu) k hm)]
    simp only [capv_side_A hform hp n hr hu k hm, capv_side_E hform hp n hr hu k hm, hG1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hroot : ∀ {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ}
      (hm : 0 < m), G ((p * a ^ n + (1 - p)) * r) = c * G u →
        (gsit (sspec p n r u) k m).ipv I Mv.human St.root = F (k * f (c * G u) + m * f c) := by
    intro r u hr hu k m hm hsc
    rw [ipv_gsit hsum (gsit_adm (sspec_wf hp n hr hu) k hm)]
    simp only [capv_root_A hform hp n hr hu k hm, capv_root_E hform hp n hr hu k hm, hsc, hc,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ∀ {x y : ℝ} {k m : ℕ}, 0 ≤ f x → 0 < f y → 0 < m →
      (k : ℝ) * f x + m * f y ∈ Ioi (0 : ℝ) := fun hx hy hm =>
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hx)
      (mul_pos (Nat.cast_pos.2 hm) hy)
  have h6 := hI6 (gsit (sspec p n r u) k m) Mv.human St.root (St.node none 0)
    (gsit (sspec p n r' u') k' m') Mv.human St.root (St.node none 0) c
    (gsit_adm (sspec_wf hp n hr hu) k hm) (gsit_adm (sspec_wf hp n hr' hu') k' hm')
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) hc0 hc1
    (fun g _ => capv_root_scale hform hG1 hp n hr hu hc hsc k hm g)
    (fun g _ => capv_root_scale hform hG1 hp n hr' hu' hc hsc' k' hm' g)
    (by
      rw [hnode hr hu k hm, hnode hr' hu' k' hm']
      exact hFm (hpos (SMPowMono.f_nonneg hfm hf0 hGu) hf1 hm)
        (hpos (SMPowMono.f_nonneg hfm hf0 hGu') hf1 hm') hlt)
  rw [hroot hr hu k hm hsc, hroot hr' hu' k' hm' hsc'] at h6
  exact (hFm.lt_iff_lt (hpos (SMPowMono.f_nonneg hfm hf0 (hcm hGu)) hfc hm)
    (hpos (SMPowMono.f_nonneg hfm hf0 (hcm hGu')) hfc hm')).1 h6

/-- **One common scaling of the profiles `k · {x} + m · {1}` multiplies `f`**: if the scaling by
`b` keeps the strict order of the sums `k f(x) + m f(1)`, then `f (b x) = f b / f 1 · f x`.  The
rational comparisons of `TickPowMono.ratio_eq`, with the profiles `k · {x} + {1}` and
`(j + 1) · {1}`; no object enters.

* `x`: a number
* `f`: the function (implicit)
* `b`: the factor (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hb0`, `hb1`: `0 < b < 1`
* `hstep`: the scaling by `b` keeps the strict order of the sums

The result is `f (b * x) = f b / f 1 * f x` on `[0, 1]`. -/
theorem mul_of_step {f : ℝ → ℝ} {b : ℝ} (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hstep : ∀ {x x' : ℝ}, x ∈ Icc (0 : ℝ) 1 → x' ∈ Icc (0 : ℝ) 1 →
      ∀ {k m k' m' : ℕ}, 0 < m → 0 < m' →
        (k : ℝ) * f x + m * f 1 < k' * f x' + m' * f 1 →
          (k : ℝ) * f (b * x) + m * f b < k' * f (b * x') + m' * f b) :
    ∀ x ∈ Icc (0 : ℝ) 1, f (b * x) = f b / f 1 * f x := by
  intro x hx
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx0 : 0 ≤ f x := SMPowMono.f_nonneg hfm hf0 hx
  have hf1 : 0 < f 1 := SMPowMono.f_pos hfm hf0 one_pos le_rfl
  have hX0 : 0 ≤ f (b * x) :=
    SMPowMono.f_nonneg hfm hf0 (SMPowMono.mul_mem_Icc hb0 hb1.le hx)
  have hfb : 0 < f b := SMPowMono.f_pos hfm hf0 hb0 hb1.le
  have hr := TickPowMono.ratio_eq hx0 hf1 hX0 hfb (fun k j _ hlt => by
      have h := hstep hx h1 (k := k) (m := 1) (k' := 0) (m' := j + 1) one_pos
        (Nat.succ_pos j) (by push_cast; linarith)
      push_cast at h
      linarith)
    (fun k j _ hlt => by
      have h := hstep h1 hx (k := 0) (m := j + 1) (k' := k) (m' := 1) (Nat.succ_pos j)
        one_pos (by push_cast; linarith)
      push_cast at h
      linarith)
  rw [(div_eq_iff hfb.ne').1 hr]
  ring

/-- **(I6a) makes every scaling multiply `f`**, under the form `C = G (E a^τ)` with `G` a
continuous strictly increasing map of `[0, 1]` onto itself: for `c ∈ (0, 1)`, with `e` the
inverse of `G`, `w = e c`, `n` with `a^n < w` and `p = (1 − w)/(1 − a^n)`, the gadgets with the
side branch `u = e x` and the probability `r = e (c x) / w` of the goal give `step_lt` for every
`x`, and `mul_of_step` concludes.

* `x`: a number
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `ha1`: `a < 1`
* `hGc`: `G` is continuous on `[0, 1]`
* `hGm`: `G` is strictly increasing on `[0, 1]`
* `hG0`: `G 0 = 0`
* `hG1`: `G 1 = 1`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain
* `c`: the factor (implicit)
* `hc0`, `hc1`: `0 < c < 1`

The result is `f (c x) = f c / f 1 * f x` on `[0, 1]`. -/
theorem mul_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}
    (hform : FormOn C G a) (ha1 : a < 1) (hGc : ContinuousOn G (Icc 0 1))
    (hGm : StrictMonoOn G (Icc 0 1)) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hsum : TickIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : ∀ x ∈ Icc (0 : ℝ) 1, f (c * x) = f c / f 1 * f x := by
  obtain ⟨e, -, hem, -, -, hge, -⟩ := SMFirstGAC.exists_inv_Icc hGc hGm hG0 hG1
  have hcm : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
  obtain ⟨w, hwe, hwm, hGw⟩ : ∃ w, w = e c ∧ w ∈ Icc (0 : ℝ) 1 ∧ G w = c :=
    ⟨e c, rfl, hge c hcm⟩
  have hw0 : 0 < w := by
    rcases eq_or_lt_of_le hwm.1 with h | h
    · rw [← h, hG0] at hGw
      exact absurd hGw hc0.ne
    · exact h
  have hw1 : w < 1 := by
    rcases eq_or_lt_of_le hwm.2 with h | h
    · rw [h, hG1] at hGw
      exact absurd hGw hc1.ne'
    · exact h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hw0 ha1
  have hden : 0 < 1 - a ^ n := sub_pos.2 (hn.trans hw1)
  obtain ⟨p, hpdef⟩ : ∃ p, p = (1 - w) / (1 - a ^ n) := ⟨_, rfl⟩
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    rw [hpdef]
    exact ⟨div_nonneg (sub_nonneg.2 hw1.le) hden.le, (div_le_one hden).2 (by linarith)⟩
  have hpw : p * a ^ n + (1 - p) = w := by
    rw [hpdef]
    field_simp
    ring
  have hcoin : ∀ x ∈ Icc (0 : ℝ) 1, ∃ r u : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (0 : ℝ) 1 ∧
      G u = x ∧ G ((p * a ^ n + (1 - p)) * r) = c * G u := by
    intro x hx
    have hcx : c * x ∈ Icc (0 : ℝ) 1 := SMPowMono.mul_mem_Icc hc0 hc1.le hx
    obtain ⟨hum, hGu⟩ := hge x hx
    obtain ⟨hvm, hGv⟩ := hge (c * x) hcx
    have hle : e (c * x) ≤ w := by
      rw [hwe]
      exact hem.monotoneOn hcx hcm (mul_le_of_le_one_right hc0.le hx.2)
    refine ⟨e (c * x) / w, e x, ⟨div_nonneg hvm.1 hw0.le, (div_le_one hw0).2 hle⟩, hum, hGu, ?_⟩
    rw [hpw, mul_div_cancel₀ _ hw0.ne', hGv, hGu]
  refine mul_of_step hfm hsum.2.1 hc0 hc1 ?_
  intro x x' hx hx' k m k' m' hm hm' hlt
  obtain ⟨r, u, hr, hu, hGu, hsc⟩ := hcoin x hx
  obtain ⟨r', u', hr', hu', hGu', hsc'⟩ := hcoin x' hx'
  have h := step_lt (k := k) (m := m) (k' := k') (m' := m') hform hG1 hsum hfm hI6 hp hc0 hc1
    (hpw.symm ▸ hGw) hr hu hr' hu' (hGu.symm ▸ hx) (hGu'.symm ▸ hx') hsc hsc' hm hm'
    (by rw [hGu, hGu']; exact hlt)
  rw [hGu, hGu'] at h
  exact h

/-- **(I6a) with an increasing inner function gives a power, under the form `C = G (E a^τ)`** on
the Tick domain, for every continuous strictly increasing map `G` of `[0, 1]` onto itself:
`SMPowMono.power_of_mul` with `mul_of_i6a`.  `TickPowMono.power_of_i6a` is the case
`G q = q ^ s`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `G`: the function of the form (implicit)
* `a`: the factor per tick (implicit)
* `hform`: `FormOn C G a`
* `ha1`: `a < 1`
* `hGc`: `G` is continuous on `[0, 1]`
* `hGm`: `G` is strictly increasing on `[0, 1]`
* `hG0`: `G 0 = 0`
* `hG1`: `G 1 = 1`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}
    (hform : FormOn C G a) (ha1 : a < 1) (hGc : ContinuousOn G (Icc 0 1))
    (hGm : StrictMonoOn G (Icc 0 1)) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hsum : TickIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ :=
  SMPowMono.power_of_mul hsum.1 hfm hsum.2.1 fun _ hc0 hc1 =>
    ⟨_, mul_of_i6a hform ha1 hGc hGm hG0 hG1 hsum hfm hI6 hc0 hc1⟩

/-- **(I6a) with an increasing inner function gives a power, under the level C alone**, on the
Tick domain: with (C1c), (C2a), (C3-t) and (C4-t), (C5a) read at the end of the event, the sum
form (A-I) with `f` strictly increasing on `[0, 1]` and (I6a), the inner function is a power on
`[0, 1]`.  No selection axiom of the level C ((CD-t), (CD-tr)), no named hypothesis and no
hypothesis of realisation is used: `LevelCEndPow.tick_capv_eq` gives the form, and the gadgets
realise the profiles.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_levelC {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} (h1 : AxiomC1cTick C)
    (h2 : AxiomC2aTick C) (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C)
    (hsum : TickIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ := by
  obtain ⟨a, -, ha1, hC⟩ := LevelCEndPow.tick_capv_eq h1 h2 h3 h4 h5
  exact power_of_i6a (G := fun q => TickFirstGAC.lawCap C (TickFirstGAC.mixLaw q 0))
    (fun σ h g x hA hg hx => (hC σ h g x hA hg hx).2) ha1
    (TickFirstGAC.lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => TickFirstGAC.lawCap_lt h1 h2 h3 h5 0 hq hq' hlt)
    (TickFirstGAC.lawCap_zero h1 h2 0) (TickFirstGAC.lawCap_one_zero h1 h3) hsum hfm hI6

end I6aMono

end SafeAgents

import Trial.Power.WholeCountLocal

/-!
# Trial: the form that the axioms force on a function of the data

The algebra of the characterisation of the count `V`, on a function `Φ` of finite multisets of
waypoints, with no hierarchy. `BaseLaws`: the axioms (V0) *end*, (V2), (V3), (V5) and (V6) *split of
a state*, read on `Φ`. With the gain of a waypoint, `gain Φ e = Φ {e} − 1`:

* `BaseLaws.sum`: `Φ m = 1 + ∑ gain`; `exists_exponent`: for a landing at once the gain is
  `v^(1−ζ) c^ζ x` with one `ζ > 0`, by the core (`Trial/Power/WholeCountCore.lean`).
* `gain_later`: every gain is proportional to the count after the waypoint, also for a random wait.
* `gain_after`: the gain of a path is the product of the gains.
* `gain_form`: `gain e = A(α) · v^(1−ζ) · B(μ) · x` for a waypoint with the weight `α` of the
  action, the volume `v`, the law `μ` of the wait and the count `x` after it. (V4) says what `B`
  is, and the axioms on actions say what `A` is.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeCount

variable {A : Type}

/-- **The axioms that do not speak about the length of a wait or about actions**, read on `Φ`.

* `Φ`: the function of the data
* `ok`: the condition on a waypoint

The result is a proposition, the conjunction of the fields. -/
structure BaseLaws (Φ : Multiset WayDatum → ℝ) (ok : WayDatum → Prop) : Prop where
  /-- (V0) with no waypoint the count is 1 -/
  theEnd : CountAxiom.theEnd.OnData Φ ok
  /-- (V2) separate -/
  separate : CountAxiom.separate.OnData Φ ok
  /-- (V3) flat -/
  flat : CountAxiom.flat.OnData Φ ok
  /-- (V5) a larger probability counts more -/
  likelier : CountAxiom.likelier.OnData Φ ok
  /-- (V5) the unit -/
  unit : CountAxiom.unit.OnData Φ ok
  /-- (V6) a state split in two -/
  split : CountAxiom.split.OnData Φ ok

/-- **What a waypoint adds** beside no other waypoint.

* `Φ`: the function of the data
* `e`: the waypoint

The result is `Φ {e} − 1`. -/
def gain (Φ : Multiset WayDatum → ℝ) (e : WayDatum) : ℝ := Φ {e} - 1

/-- **A landing at once**, with no action of the human.

* `v`: the volume
* `c`: the probability
* `x`: the count after it

The result is the waypoint with the law `c δ₀`. -/
noncomputable def nowDatum (v c x : ℝ) : WayDatum := ⟨1, v, c • Meas.pure 0, x⟩

/-- a landing at once fits all weights.

* `A`: the humans' actions (implicit)
* `ψ`: the weights of the actions (implicit)
* `v`, `c`, `x`: the waypoint (implicit)
* `hv`, `hc`, `hc1`, `hx`: `0 < v`, `0 ≤ c ≤ 1`, `1 ≤ x`

The result is `(nowDatum v c x).Fits ψ`. -/
theorem nowDatum_fits {ψ : A → ℝ} {v c x : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : 1 ≤ x) : (nowDatum v c x).Fits ψ :=
  ⟨Or.inl rfl, hv, isWaitLaw_sure le_rfl hc hc1, hx⟩

/-- a waypoint after a landing at once.

* `v`, `c`, `x`: the landing
* `e`: the waypoint

The result is that the path has the weight of `e`, the volume `v * e.vol`, the law `c • e.law` and
the count after `e`. -/
theorem nowDatum_after (v c x : ℝ) (e : WayDatum) :
    (nowDatum v c x).after e = ⟨e.act, v * e.vol, c • e.law, e.later⟩ :=
  WayDatum.ext (one_mul _) rfl (waitConv_now_left c e.law) rfl

/-- a landing at once after a waypoint.

* `v`, `c`, `x`: the landing
* `e`: the waypoint

The result is that the path has the weight of `e`, the volume `e.vol * v`, the law `c • e.law` and
the count `x` after it. -/
theorem after_nowDatum (v c x : ℝ) (e : WayDatum) :
    e.after (nowDatum v c x) = ⟨e.act, e.vol * v, c • e.law, x⟩ :=
  WayDatum.ext (mul_one _) rfl (waitConv_now_right c e.law) rfl

namespace BaseLaws

variable {Φ : Multiset WayDatum → ℝ} {ψ : A → ℝ}

/-- **The count is 1 plus the sum of the gains.**

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `hb`: the axioms on `Φ`
* `m`: the waypoints (implicit)
* `hm`: they fit the weights

The result is that equality. -/
theorem sum (hb : BaseLaws Φ (WayDatum.Fits ψ)) {m : Multiset WayDatum}
    (hm : ∀ e ∈ m, e.Fits ψ) : Φ m = 1 + (m.map (gain Φ)).sum := by
  have h0 : Φ 0 = 1 := hb.theEnd
  induction m using Multiset.induction_on with
  | empty => simpa using h0
  | cons e m ih =>
    have he := hm e (Multiset.mem_cons_self _ _)
    have hm' : ∀ a ∈ m, a.Fits ψ := fun a ha => hm a (Multiset.mem_cons_of_mem ha)
    have h := hb.separate e m 0 he hm' (fun a ha => absurd ha (Multiset.notMem_zero a))
    rw [h0, ih hm'] at h
    rw [Multiset.map_cons, Multiset.sum_cons, gain]
    have e1 : Φ {e} = Φ (e ::ₘ 0) := rfl
    rw [e1]
    linarith

/-- **A goal is a path**, for the gains: a waypoint that leads to the waypoints `m` adds what it
adds if the play ends there and what the paths through it to `m` add.

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `hb`: the axioms on `Φ`
* `k`: the waypoint
* `m`: the waypoints after it (implicit)
* `hk`: `k` fits the weights
* `h1`: `1 ≤ Φ m`
* `hm`, `hkm`: the waypoints of `m` and the paths fit the weights

The result is that equality. -/
theorem gain_flat (hb : BaseLaws Φ (WayDatum.Fits ψ)) (k : WayDatum) {m : Multiset WayDatum}
    (hk : k.Fits ψ) (h1 : 1 ≤ Φ m) (hm : ∀ e ∈ m, e.Fits ψ)
    (hkm : ∀ e ∈ m, (k.after e).Fits ψ) : gain Φ { k with later := Φ m } =
      gain Φ { k with later := 1 } + (m.map fun e => gain Φ (k.after e)).sum := by
  have h0 : Φ 0 = 1 := hb.theEnd
  have hx : ∀ x : ℝ, 1 ≤ x → WayDatum.Fits ψ { k with later := x } := fun x hx =>
    ⟨hk.act, hk.vol_pos, hk.wait, hx⟩
  have h := hb.flat k m 0 (hx _ h1) (hx _ h0.symm.le) hm hkm
    (fun a ha => absurd ha (Multiset.notMem_zero a))
  rw [h0, add_zero, hb.sum (m := _ ::ₘ m.map k.after) (fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hx 1 le_rfl
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      exact hkm b hb), Multiset.map_cons, Multiset.sum_cons, Multiset.map_map] at h
  have e1 : gain Φ { k with later := Φ m } = Φ ({ k with later := Φ m } ::ₘ 0) - 1 := rfl
  rw [e1, h, add_sub_cancel_left]
  rfl

/-- **The gains of landings at once meet the axioms on a term** (`TermAxioms`).

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `hb`: the axioms on `Φ`

The result is `TermAxioms` for `t v c x = gain Φ (nowDatum v c x)`. -/
theorem termAxioms (hb : BaseLaws Φ (WayDatum.Fits ψ)) :
    TermAxioms fun v c x => gain Φ (nowDatum v c x) := by
  have h0 : Φ 0 = 1 := hb.theEnd
  have none : ∀ a ∈ (0 : Multiset WayDatum), a.Fits ψ := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  refine ⟨fun v c hv hc hc1 m hm hS => ?_, fun v c c' x hv hc hcc hc' hx => ?_, ?_,
    fun v v' c x hv hv' hc hc1 hx => ?_⟩
  · let g : ℝ × ℝ × ℝ → WayDatum := fun e => nowDatum e.1 e.2.1 e.2.2
    have hg : ∀ e ∈ m.map g, e.Fits ψ := fun e he => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 he
      have r := hm b hb
      exact nowDatum_fits r.vol r.cap r.cap_le r.later
    have hs : Φ (m.map g) = 1 + termSum (fun v c x => gain Φ (nowDatum v c x)) m := by
      rw [hb.sum hg, Multiset.map_map]
      rfl
    have hafter : ∀ e : ℝ × ℝ × ℝ,
        (nowDatum v c 1).after (g e) = nowDatum (v * e.1) (c * e.2.1) e.2.2 := fun e => by
      rw [nowDatum_after]
      show (⟨1, v * e.1, c • e.2.1 • Meas.pure 0, e.2.2⟩ : WayDatum) = _
      rw [smul_smul]
      rfl
    have h := hb.gain_flat (nowDatum v c 1) (m := m.map g) (nowDatum_fits hv hc hc1 le_rfl)
      (by rw [hs]; linarith) hg (fun e he => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 he
        have r := hm b hb
        rw [hafter]
        exact nowDatum_fits (mul_pos hv r.vol) (mul_nonneg hc r.cap)
          ((mul_le_of_le_one_right hc r.cap_le).trans hc1) r.later)
    rw [hs, Multiset.map_map] at h
    refine h.trans (congrArg (gain Φ (nowDatum v c 1) + ·) ?_)
    rw [termSum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun e _ => ?_)
    simp only [Function.comp_apply, hafter]
  · have h := hb.likelier (nowDatum v c x) c c' 0 hcc
      (nowDatum_fits hv hc (hcc.le.trans hc') hx)
      (nowDatum_fits hv (hc.trans hcc.le) hc' hx) none
    exact sub_lt_sub_right h 1
  · have hf : (nowDatum 1 1 1).Fits ψ := nowDatum_fits one_pos zero_le_one le_rfl le_rfl
    rw [nowDatum, one_smul] at hf
    have h := hb.unit (by rw [h0]; exact hf)
    rw [h0] at h
    show Φ {nowDatum 1 1 1} - 1 = 1
    rw [nowDatum, one_smul, h]
    norm_num
  · have hs : 0 < v + v' := add_pos hv hv'
    have hq : ∀ u, 0 < u → u ≤ v + v' → 0 ≤ u / (v + v') ∧ u / (v + v') ≤ 1 := fun u hu hus =>
      ⟨(div_pos hu hs).le, (div_le_one hs).2 hus⟩
    have hn : ∀ u, 0 < u → u ≤ v + v' → (⟨1, u, (u / (v + v')) • c • Meas.pure 0, x⟩ : WayDatum) =
        nowDatum u (c * (u / (v + v'))) x := fun u _ _ => by
      rw [smul_smul, mul_comm]
      rfl
    have hf : ∀ u, 0 < u → u ≤ v + v' → (nowDatum u (c * (u / (v + v'))) x).Fits ψ :=
      fun u hu hus => nowDatum_fits hu (mul_nonneg hc (hq u hu hus).1)
        ((mul_le_of_le_one_right hc (hq u hu hus).2).trans hc1) hx
    have f1 := hf v hv (by linarith)
    have f2 := hf v' hv' (by linarith)
    have h := hb.split (nowDatum (v + v') c x) v v' 0 (nowDatum_fits hs hc hc1 hx)
      (by rw [← hn v hv (by linarith)] at f1; exact f1)
      (by rw [← hn v' hv' (by linarith)] at f2; exact f2) none
    have e : Φ (nowDatum v (c * (v / (v + v'))) x ::ₘ
        nowDatum v' (c * (v' / (v + v'))) x ::ₘ 0) = 1 + (gain Φ (nowDatum v (c * (v / (v + v'))) x)
          + (gain Φ (nowDatum v' (c * (v' / (v + v'))) x) + 0)) := by
      rw [hb.sum (fun a ha => by
        rcases Multiset.mem_cons.1 ha with rfl | ha
        · exact f1
        · rcases Multiset.mem_cons.1 ha with rfl | ha
          · exact f2
          · exact none a ha), Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero]
    rw [← hn v hv (by linarith), ← hn v' hv' (by linarith)] at e ⊢
    have h' := h.trans e
    show Φ (nowDatum (v + v') c x ::ₘ 0) - 1 = _
    have h'' : Φ (nowDatum (v + v') c x ::ₘ 0) = _ := h'
    rw [h'']
    ring

/-- **The exponent**: there is one `ζ > 0` such that a landing at once in a state of volume `v`,
with the probability `c` and the count `x` after it, adds `v^(1−ζ) c^ζ x`.

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `hb`: the axioms on `Φ`

The result is that `ζ`. -/
theorem exists_exponent (hb : BaseLaws Φ (WayDatum.Fits ψ)) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x → gain Φ (nowDatum v c x) = termReal ζ v c * x :=
  hb.termAxioms.form

variable {ζ : ℝ} (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
  gain Φ (nowDatum v c x) = termReal ζ v c * x)

include hζ

/-- **A landing at once before a waypoint** multiplies its gain.

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `hb`: the axioms on `Φ`
* `e`: the waypoint (implicit)
* `he`: it fits the weights
* `v`, `c`: the volume and the probability of the landing (implicit)
* `hv`, `hc`, `hc1`: `0 < v`, `0 ≤ c ≤ 1`

The result is `gain (nowDatum v c 1).after e = termReal ζ v c * gain e`. -/
theorem gain_now_after (hb : BaseLaws Φ (WayDatum.Fits ψ)) {e : WayDatum} (he : e.Fits ψ)
    {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    gain Φ ((nowDatum v c 1).after e) = termReal ζ v c * gain Φ e := by
  have hu : (nowDatum 1 1 1).Fits ψ := nowDatum_fits one_pos zero_le_one le_rfl le_rfl
  have hu1 : gain Φ (nowDatum 1 1 1) = 1 := by
    rw [hζ 1 1 1 one_pos zero_le_one le_rfl le_rfl]; simp [termReal]
  have hk := nowDatum_fits (ψ := ψ) hv hc hc1 (le_refl (1 : ℝ))
  obtain ⟨n, hn⟩ := exists_nat_ge (-gain Φ e)
  have hm : ∀ a ∈ e ::ₘ Multiset.replicate n (nowDatum 1 1 1), a.Fits ψ := fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact he
    · rw [Multiset.eq_of_mem_replicate ha]; exact hu
  have hS := hb.sum hm
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, hu1,
    nsmul_eq_mul, mul_one] at hS
  have hau : (nowDatum v c 1).after (nowDatum 1 1 1) = nowDatum v c 1 := by
    rw [after_nowDatum]
    show (⟨1, v * 1, (1 : ℝ) • c • Meas.pure 0, 1⟩ : WayDatum) = _
    rw [mul_one, one_smul]
    rfl
  have h := hb.gain_flat _ hk (by rw [hS]; linarith) hm (fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · rw [nowDatum_after]
      exact ⟨he.act, mul_pos hv he.vol_pos, isWaitLaw_smul he.wait hc hc1, he.one_le⟩
    · rw [Multiset.eq_of_mem_replicate ha, hau]; exact hk)
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, hau,
    nsmul_eq_mul, hS] at h
  have e1 := hζ v c (1 + (gain Φ e + n)) hv hc hc1 (by linarith)
  have e2 := hζ v c 1 hv hc hc1 le_rfl
  have h' : gain Φ (nowDatum v c (1 + (gain Φ e + n))) = gain Φ (nowDatum v c 1) +
      (gain Φ ((nowDatum v c 1).after e) + n * gain Φ (nowDatum v c 1)) := h
  rw [e1, e2] at h'
  linarith

/-- **Every gain is proportional to the count after the waypoint**, also when the wait is random.

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `hb`: the axioms on `Φ`
* `e`: the waypoint (implicit)
* `he`: it fits the weights
* `x`: the count after it (implicit)
* `hx`: `1 ≤ x`

The result is `gain {e with later := x} = gain {e with later := 1} * x`. -/
theorem gain_later (hb : BaseLaws Φ (WayDatum.Fits ψ)) {e : WayDatum} (he : e.Fits ψ) {x : ℝ}
    (hx : 1 ≤ x) : gain Φ { e with later := x } = gain Φ { e with later := 1 } * x := by
  have he1 : WayDatum.Fits ψ { e with later := 1 } := ⟨he.act, he.vol_pos, he.wait, le_rfl⟩
  have hu : (nowDatum 1 1 1).Fits ψ := nowDatum_fits one_pos zero_le_one le_rfl le_rfl
  have hu1 : gain Φ (nowDatum 1 1 1) = 1 := by
    rw [hζ 1 1 1 one_pos zero_le_one le_rfl le_rfl]; simp [termReal]
  have hau : e.after (nowDatum 1 1 1) = { e with later := 1 } := by
    rw [after_nowDatum, mul_one, one_smul]
  set M := ⌊x - 1⌋₊ with hM
  have hM0 : (M : ℝ) ≤ x - 1 := Nat.floor_le (sub_nonneg.2 hx)
  have hM1 : x - 1 < M + 1 := Nat.lt_floor_add_one _
  rcases eq_or_lt_of_le hM0 with h0 | hlt
  · -- a whole number of units
    have hm : ∀ a ∈ Multiset.replicate M (nowDatum 1 1 1), a.Fits ψ := fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha]; exact hu
    have hS := hb.sum hm
    rw [Multiset.map_replicate, Multiset.sum_replicate, hu1, nsmul_eq_mul, mul_one, h0,
      add_sub_cancel] at hS
    have h := hb.gain_flat e he (by rw [hS]; exact hx) hm (fun a ha => by
      rw [Multiset.eq_of_mem_replicate ha, hau]; exact he1)
    rw [Multiset.map_replicate, Multiset.sum_replicate, hau, nsmul_eq_mul, hS, h0] at h
    linarith
  · -- units and a share `r`
    set r := x - 1 - M with hr
    have hr0 : 0 < r := sub_pos.2 hlt
    have hr1 : r ≤ 1 := by linarith
    have hf := nowDatum_fits (ψ := ψ) hr0 hr0.le hr1 (le_refl (1 : ℝ))
    have hgr : gain Φ (nowDatum r r 1) = r := by
      rw [hζ r r 1 hr0 hr0.le hr1 le_rfl, termReal, ← Real.rpow_add hr0, sub_add_cancel,
        Real.rpow_one, mul_one]
    have hm : ∀ a ∈ nowDatum r r 1 ::ₘ Multiset.replicate M (nowDatum 1 1 1), a.Fits ψ :=
      fun a ha => by
        rcases Multiset.mem_cons.1 ha with rfl | ha
        · exact hf
        · rw [Multiset.eq_of_mem_replicate ha]; exact hu
    have hS := hb.sum hm
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate,
      hu1, hgr, nsmul_eq_mul, mul_one, show 1 + (r + (M : ℝ)) = x by rw [hr]; ring] at hS
    -- the share after `e` is `e` after the share
    have hcomm : e.after (nowDatum r r 1) = (nowDatum r r 1).after { e with later := 1 } := by
      rw [after_nowDatum, nowDatum_after, mul_comm]
    have hfa : (e.after (nowDatum r r 1)).Fits ψ := by
      rw [after_nowDatum]
      exact ⟨he.act, mul_pos he.vol_pos hr0, isWaitLaw_smul he.wait hr0.le hr1, le_rfl⟩
    have h := hb.gain_flat e he (by rw [hS]; exact hx) hm (fun a ha => by
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · exact hfa
      · rw [Multiset.eq_of_mem_replicate ha, hau]; exact he1)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, hau,
      nsmul_eq_mul, hS, hcomm, hb.gain_now_after hζ he1 hr0 hr0.le hr1] at h
    have ht : termReal ζ r r = r := by
      have := hgr
      rwa [hζ r r 1 hr0 hr0.le hr1 le_rfl, mul_one] at this
    rw [ht, hr] at h
    rw [h]
    ring

/-- **The gain of a path is the product of the gains.**

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `hb`: the axioms on `Φ`
* `k`, `e`: the waypoints (implicit)
* `hk`, `he`, `hke`: they and the path fit the weights

The result is `gain (k.after e) = gain {k with later := 1} * gain e`. -/
theorem gain_after (hb : BaseLaws Φ (WayDatum.Fits ψ)) {k e : WayDatum} (hk : k.Fits ψ)
    (he : e.Fits ψ) (hke : (k.after e).Fits ψ) :
    gain Φ (k.after e) = gain Φ { k with later := 1 } * gain Φ e := by
  have hu : (nowDatum 1 1 1).Fits ψ := nowDatum_fits one_pos zero_le_one le_rfl le_rfl
  have hu1 : gain Φ (nowDatum 1 1 1) = 1 := by
    rw [hζ 1 1 1 one_pos zero_le_one le_rfl le_rfl]; simp [termReal]
  have hau : k.after (nowDatum 1 1 1) = { k with later := 1 } := by
    rw [after_nowDatum, mul_one, one_smul]
  obtain ⟨n, hn⟩ := exists_nat_ge (-gain Φ e)
  have hm : ∀ a ∈ e ::ₘ Multiset.replicate n (nowDatum 1 1 1), a.Fits ψ := fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact he
    · rw [Multiset.eq_of_mem_replicate ha]; exact hu
  have hS := hb.sum hm
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, hu1,
    nsmul_eq_mul, mul_one] at hS
  have h1 : 1 ≤ 1 + (gain Φ e + n) := by linarith
  have h := hb.gain_flat k hk (by rw [hS]; exact h1) hm (fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hke
    · rw [Multiset.eq_of_mem_replicate ha, hau]
      exact ⟨hk.act, hk.vol_pos, hk.wait, le_rfl⟩)
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate, hau,
    nsmul_eq_mul, hS, hb.gain_later hζ hk h1] at h
  linarith

/-- **The form of a gain**: a factor for the weight of the action, `v^(1−ζ)`, a factor for the law
of the wait, and the count after the waypoint.

* `A`: the humans' actions (implicit)
* `Φ`, `ψ`: the function of the data and the weights of the actions (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `hb`: the axioms on `Φ`
* `e`: the waypoint (implicit)
* `he`: it fits the weights

The result is that product. -/
theorem gain_form (hb : BaseLaws Φ (WayDatum.Fits ψ)) {e : WayDatum} (he : e.Fits ψ) :
    gain Φ e = gain Φ ⟨e.act, 1, Meas.pure 0, 1⟩ * e.vol ^ (1 - ζ) * gain Φ ⟨1, 1, e.law, 1⟩ *
      e.later := by
  have h0 : IsWaitLaw (Meas.pure 0) := by
    simpa using isWaitLaw_sure (le_refl (0 : ℝ)) zero_le_one le_rfl
  have hc0 : ∀ μ : Meas ℝ ℝ, waitConv (Meas.pure 0) μ = μ := fun μ => by
    simpa using waitConv_now_left 1 μ
  -- the law and the count after
  have f1 : WayDatum.Fits ψ ⟨1, 1, e.law, e.later⟩ := ⟨Or.inl rfl, one_pos, he.wait, he.one_le⟩
  have e1 : gain Φ ⟨1, 1, e.law, e.later⟩ = gain Φ ⟨1, 1, e.law, 1⟩ * e.later :=
    hb.gain_later hζ f1 he.one_le
  -- the volume
  have e2 := hb.gain_now_after hζ f1 he.vol_pos zero_le_one le_rfl
  rw [nowDatum_after, mul_one, one_smul] at e2
  -- the action
  have f2 : WayDatum.Fits ψ ⟨1, e.vol, e.law, e.later⟩ :=
    ⟨Or.inl rfl, he.vol_pos, he.wait, he.one_le⟩
  have f3 : WayDatum.Fits ψ ⟨e.act, 1, Meas.pure 0, 1⟩ := ⟨he.act, one_pos, h0, le_rfl⟩
  have e3 : WayDatum.after ⟨e.act, 1, Meas.pure 0, 1⟩ ⟨1, e.vol, e.law, e.later⟩ = e :=
    WayDatum.ext (mul_one _) (one_mul _) (hc0 _) rfl
  have e4 := hb.gain_after hζ f3 f2 (by rw [e3]; exact he)
  rw [e3, e2, e1] at e4
  rw [e4, termReal, Real.one_rpow]
  ring

end BaseLaws

end WholeCount

end SafeAgents

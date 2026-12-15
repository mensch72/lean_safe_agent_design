import SafeAgents.Power.Axioms.FirstIP
import Trial.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.PaperC

/-!
# Trial: parts 3 and 4 of Proposition 2, corrected, proved: `FirstTheoremIP34E` (step T6)

Step T6 of `notes/phase-a-gac-ip.md`, Section 9: the proof of its Section 6, steps 1 to 7, for
the claim `FirstTheoremIP34E` (`Trial/Power/Axioms/FirstTheorems.lean`, unchanged, rule 37). It
stays in the trial with the claim, since both name the EMPO paper's capability `paperC`, which
enters the library in Phase B (`notes/phase-a-move.md`).

Write `C = paperC γ_h`, `γ_C = gacGap C`, `V₀ = gacValues C = [0, γ_C] ∪ {1}`, and `f`, `F` for
the inner and outer functions of the separable form (`IPSeparable`).

* **Step 1** `ip34E_scale_lt`: the gadget with `p = c / γ_h` and `q = 0` before the root of R3
  for the values `vs` on `V₀` scales the profile `{1} + vs` by `c` and adds `1`, `0` and
  `γ_h (1 − p)` (`capProfile_paperC_gadget`); with (I-RK) and the sum form, `∑ f vs < ∑ f ws`
  implies `∑ f (c vs) < ∑ f (c ws)` for every `c ∈ (0, γ_h)`.
* **Step 2** `ip34E_scale_le`, `ip34E_scale_eq`: the orders `≤` and `=` are kept; an equality
  is approached by one more entry `ε ∈ (0, γ_C]` on one side, `ε → 0` (continuity of `f` at 0).
* **Step 3** `ip34E_mul_of_pairs`, on values: if `f x + f y = 2 f z` implies
  `f (c x) + f (c y) = 2 f (c z)` on `[0, γ_C]` (step 2 for `{x, y}` and `{z, z}`), then
  `f (c x) = a f x` there. `ψ_c = f (c g (·))` with `g` the inverse of `f` on `[0, γ_C]`
  satisfies Jensen's equation on `[0, f γ_C]`; the continuity of `ψ_c`, which F2 needs: `f` is
  an order isomorphism from `[0, γ_C]` onto `[0, f γ_C]`, whose inverse is continuous
  (`OrderIso.continuous`) and is extended to `ℝ` by `Set.projIcc`. Then F2 (`jensen_affine_Icc`),
  and `ψ_c 0 = 0`.
* **Step 4** `ip34E_power`, on values: F3 (`halfLine_affine`) for `H u = log f (γ_C e^{−u})` with
  `s₀ = −log γ_h`, the factor `c = e^{−t}`: `f x = β x^ζ` on `(0, γ_C]`, `β > 0`.
* **Steps 5 to 7** in `firstTheoremIP34E`: step 6 first, the outer function by T3 (`logOuter`);
  step 7, `ζ > 1`, from the strict convexity of `f / f 1` on `[0, γ_C]`
  (`strictConvexOn_of_logForm`, F7) at `0`, `γ_C / 2`, `γ_C`; step 5, `f 1 = β`, from step 2 for
  `{1}` against a list on `[0, γ_C]` with the same sum (`exists_list_sum_eq`). Every capability
  lies in `V₀` (`LemmaV3`), where `f x / f 1 = x^ζ`.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Of the claim's hypotheses, `InvariantGeneratorScale` is not used; `AdditiveOuter`
(Q3) is used through T3; of the disjunction only (I-RK) is used (`AxiomI6ERandom.irk`). Of
`PaperCSatisfies`, (C2a), (C3), (C4a) and (C5a) are used.

**Departures from the note.** `γ_C = γ_h` is not used: steps 3 and 4 work on `[0, γ_C]`, with
the factors `c ∈ (0, γ_h)` of step 1. Step 2 adds an entry `ε → 0` in place of perturbing an
entry in `(0, γ_h)`. Step 5 uses the `N` equal entries of `exists_list_sum_eq` in place of `n`
entries `x`, and a factor `c ≤ min (γ_h, γ_C) / 2`. Step 6 comes before step 7, which uses its
sum form; step 7 goes through F7, as Section 9 of the note says, and one midpoint:
`φ (γ_C / 2) < φ γ_C / 2` for `φ = f / f 1 = β x^ζ / f 1` gives `2^ζ > 2`.
-/

namespace SafeAgents

open Set Filter Topology

section Pure

variable {f : ℝ → ℝ}

/-- **step 3, on values**: if `f` is continuous and strictly increasing on `[0, 1]`, `f 0 = 0`,
`0 < γ₀ ≤ 1`, `0 ≤ c ≤ 1`, and `f x + f y = 2 f z` implies `f (c x) + f (c y) = 2 f (c z)` for
`x, y, z ∈ [0, γ₀]`, then `f (c x) = a f x` on `[0, γ₀]` for some `a`.  `ψ_c = f (c g (·))`, with
`g` the inverse of `f` on `[0, γ₀]` (continuous, through `OrderIso.continuous`), satisfies
Jensen's equation on `[0, f γ₀]`, so F2 makes it affine, and `ψ_c 0 = 0`.


* `f`: the inner function of the sum form
* `γ₀`: the right end of the interval `[0, γ₀]` (in the proof, `γ_C`)
* `c`: the factor
* `hγ₀`, `hγ₀1`: `0 < γ₀ ≤ 1`
* `hc0`, `hc1`: `0 ≤ c ≤ 1`
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hpair`: for `x, y, z ∈ [0, γ₀]`, `f x + f y = 2 f z` gives `f (c x) + f (c y) = 2 f (c z)`

The result: some `a` has `f (c x) = a f x` for every `x ∈ [0, γ₀]`. -/
private theorem ip34E_mul_of_pairs {γ₀ c : ℝ} (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0)
    (hpair : ∀ x ∈ Icc 0 γ₀, ∀ y ∈ Icc 0 γ₀, ∀ z ∈ Icc 0 γ₀, f x + f y = 2 * f z →
      f (c * x) + f (c * y) = 2 * f (c * z)) :
    ∃ a : ℝ, ∀ x ∈ Icc 0 γ₀, f (c * x) = a * f x := by
  have hsub : Icc 0 γ₀ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hγ₀1
  have hmono : StrictMonoOn f (Icc 0 γ₀) := hfm.mono hsub
  have hγ₀m : γ₀ ∈ Icc 0 γ₀ := ⟨hγ₀.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc 0 γ₀ := ⟨le_rfl, hγ₀.le⟩
  have hfγ : 0 < f γ₀ := hf0 ▸ hmono h0m hγ₀m hγ₀
  have hmaps : ∀ x ∈ Icc 0 γ₀, f x ∈ Icc 0 (f γ₀) := fun x hx =>
    ⟨hf0 ▸ hmono.monotoneOn h0m hx hx.1, hmono.monotoneOn hx hγ₀m hx.2⟩
  -- `f` as an order isomorphism from `[0, γ₀]` onto `[0, f γ₀]`
  let φ : Icc (0 : ℝ) γ₀ → Icc (0 : ℝ) (f γ₀) := fun x => ⟨f x, hmaps x x.2⟩
  have hφ : StrictMono φ := fun x y hxy => hmono x.2 y.2 hxy
  have hφs : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hγ₀.le (hfc.mono hsub) (by rw [hf0]; exact hu)
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  -- its inverse, extended to `ℝ` by the projection onto `[0, f γ₀]`, is continuous
  let g : ℝ → ℝ := fun u =>
    ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm (projIcc 0 (f γ₀) hfγ.le u) : ℝ)
  have hgc : Continuous g :=
    continuous_subtype_val.comp
      ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm.continuous.comp continuous_projIcc)
  have hgm : ∀ u, g u ∈ Icc 0 γ₀ := fun u => Subtype.property _
  have hfg : ∀ u ∈ Icc 0 (f γ₀), f (g u) = u := by
    intro u hu
    have := congrArg Subtype.val (StrictMono.orderIsoOfSurjective_self_symm_apply φ hφ hφs
      (projIcc 0 (f γ₀) hfγ.le u))
    rw [projIcc_of_mem _ hu] at this
    simp only [g]
    rw [projIcc_of_mem _ hu]
    exact this
  have hgf : ∀ x ∈ Icc 0 γ₀, g (f x) = x := fun x hx =>
    hmono.injOn (hgm _) hx (hfg _ (hmaps x hx))
  have hg0 : g 0 = 0 := by
    have := hgf 0 h0m
    rwa [hf0] at this
  -- `ψ_c = f (c · g (·))` satisfies Jensen's equation on `[0, f γ₀]` and is continuous
  have hψc : ContinuousOn (fun u => f (c * g u)) (Icc 0 (f γ₀)) :=
    (hfc.comp_continuous (continuous_const.mul hgc) fun u =>
      ⟨mul_nonneg hc0 (hgm u).1, show c * g u ≤ 1 by nlinarith [(hgm u).1, (hgm u).2]⟩).continuousOn
  have hJ : ∀ u ∈ Icc 0 (f γ₀), ∀ v ∈ Icc 0 (f γ₀),
      f (c * g ((u + v) / 2)) = (f (c * g u) + f (c * g v)) / 2 := by
    intro u hu v hv
    have hm : (u + v) / 2 ∈ Icc 0 (f γ₀) := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    have := hpair (g u) (hgm u) (g v) (hgm v) (g ((u + v) / 2)) (hgm _)
      (by rw [hfg u hu, hfg v hv, hfg _ hm]; ring)
    linarith
  obtain ⟨a, b, hab⟩ := jensen_affine_Icc hψc hJ
  have hb : b = 0 := by
    have := hab 0 ⟨le_rfl, hfγ.le⟩
    rw [hg0, mul_zero, hf0, mul_zero, zero_add] at this
    exact this.symm
  refine ⟨a, fun x hx => ?_⟩
  have := hab (f x) (hmaps x hx)
  rw [hgf x hx, hb, add_zero] at this
  exact this

/-- **step 4, on values**: if `f` is continuous and strictly increasing on `[0, 1]`, `f 0 = 0`,
and for every factor `c ∈ (0, γ)` there is `a` with `f (c x) = a f x` on `[0, γ₀]`, then
`f x = β x^ζ` on `(0, γ₀]` with `β > 0`.  F3 for `H u = log f (γ₀ e^{−u})` on `[0, ∞)` with
`s₀ = −log γ`: the factor `c = e^{−t}` gives `H (u + t) = log a + H u`.


* `f`: the inner function of the sum form
* `γ`: the bound of the factors (in the proof, `γ_h`)
* `γ₀`: the right end of the interval (in the proof, `γ_C`)
* `hγ0`, `hγ1`: `0 < γ ≤ 1`
* `hγ₀`, `hγ₀1`: `0 < γ₀ ≤ 1`
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hmul`: for every `c ∈ (0, γ)` some `a` has `f (c x) = a f x` on `[0, γ₀]`

The result: some `β > 0` and `ζ` have `f x = β x^ζ` for every `x ∈ (0, γ₀]`. -/
private theorem ip34E_power {γ γ₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγ₀ : 0 < γ₀)
    (hγ₀1 : γ₀ ≤ 1)
    (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hmul : ∀ c, 0 < c → c < γ → ∃ a : ℝ, ∀ x ∈ Icc 0 γ₀, f (c * x) = a * f x) :
    ∃ β ζ : ℝ, 0 < β ∧ ∀ x ∈ Ioc 0 γ₀, f x = β * x ^ ζ := by
  have hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < f x := fun x hx =>
    hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hmem : ∀ u : ℝ, 0 ≤ u → γ₀ * Real.exp (-u) ∈ Ioc 0 γ₀ := fun u hu =>
    ⟨mul_pos hγ₀ (Real.exp_pos _),
      mul_le_of_le_one_right hγ₀.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hu))⟩
  have hHc : ContinuousOn (fun u => Real.log (f (γ₀ * Real.exp (-u)))) (Ici 0) := by
    refine ContinuousOn.log (hfc.comp (by fun_prop) fun u hu => ?_) fun u hu => ?_
    · exact ⟨(hmem u hu).1.le, (hmem u hu).2.trans hγ₀1⟩
    · exact (hpos _ ⟨(hmem u hu).1, (hmem u hu).2.trans hγ₀1⟩).ne'
  have hshift : ∀ t, -Real.log γ < t → ∀ u, 0 ≤ u → ∀ v, 0 ≤ v →
      Real.log (f (γ₀ * Real.exp (-(u + t)))) - Real.log (f (γ₀ * Real.exp (-u))) =
        Real.log (f (γ₀ * Real.exp (-(v + t)))) - Real.log (f (γ₀ * Real.exp (-v))) := by
    intro t ht u hu v hv
    have hc0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hcγ : Real.exp (-t) < γ := by
      rw [← Real.exp_log hγ0]
      exact Real.exp_lt_exp.2 (by linarith)
    obtain ⟨a, ha⟩ := hmul _ hc0 hcγ
    have key : ∀ w : ℝ, 0 ≤ w → Real.log (f (γ₀ * Real.exp (-(w + t)))) =
        Real.log a + Real.log (f (γ₀ * Real.exp (-w))) := by
      intro w hw
      have hx := hmem w hw
      have e : γ₀ * Real.exp (-(w + t)) = Real.exp (-t) * (γ₀ * Real.exp (-w)) := by
        rw [neg_add, Real.exp_add]
        ring
      have hfa := ha _ ⟨hx.1.le, hx.2⟩
      have hfx := hpos _ ⟨hx.1, hx.2.trans hγ₀1⟩
      have hcx : 0 < f (Real.exp (-t) * (γ₀ * Real.exp (-w))) := hpos _
        ⟨mul_pos hc0 hx.1, by nlinarith [hx.1, hx.2]⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hfa
        linarith
      rw [e, hfa, Real.log_mul ha0 hfx.ne']
    rw [key u hu, key v hv]
    ring
  obtain ⟨a, b, hab⟩ := halfLine_affine hHc hshift
  refine ⟨Real.exp (b + a * Real.log γ₀), -a, Real.exp_pos _, fun x hx => ?_⟩
  have hu : 0 ≤ Real.log (γ₀ / x) := Real.log_nonneg ((one_le_div hx.1).2 hx.2)
  have hex : γ₀ * Real.exp (-Real.log (γ₀ / x)) = x := by
    rw [Real.exp_neg, Real.exp_log (div_pos hγ₀ hx.1)]
    field_simp
  have hfx := hpos x ⟨hx.1, hx.2.trans hγ₀1⟩
  have := hab _ hu
  rw [hex, Real.log_div hγ₀.ne' hx.1.ne'] at this
  rw [← Real.exp_log hfx, this, Real.rpow_def_of_pos hx.1, ← Real.exp_add]
  congr 1
  ring

end Pure

section Model

variable {γ : ℝ} {I : RoundIPObject ℝ} {f F : ℝ → ℝ}

/-- the power at the root of R3 for the values `vs` on `V₀` under a sum form:
`F (f 1 + ∑ f vs)` (`profileModel_capProfile`).


* `γ`: the human's discount factor `γ_h` of the paper's capability `paperC γ`
* `I`: the individual power object on the Round domain over ℝ
* `f`, `F`: the inner and the outer function of the sum form
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hsum`: the sum form `I = F(∑ f(C))` with `C = paperC γ` on the Round domain (`IPSumForm`)
* `vs`: the list of capabilities realised by R3 (`profileModel vs (gacInv (paperC γ))`)
* `hvs`: its entries lie in `V₀ = gacValues (paperC γ)`

The result: `I` of human 0 at the root of R3, under the robot's one action (`unitPolicy`), is
`F (f 1 + ∑ f vs)`. -/
private theorem ip34E_val_root (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsum : IPSumForm (paperC γ) I (roundDomain ℝ) f F) {vs : List ℝ}
    (hvs : ∀ v ∈ vs, v ∈ gacValues (paperC γ)) :
    I.val (profileModel vs (gacInv (paperC γ))) unitPolicy 0 .root =
      F (f 1 + (vs.map f).sum) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γ hγ0 hγ1
  rw [hsum _ _ _ _ (profileModel_adm vs _), sum_goals_eq_capProfile,
    profileModel_capProfile h2 h3 h4 h5 vs hvs, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_coe, Multiset.sum_coe]

/-- the power at the new state `inr 0` of the gadget with `q = 0` before the root of R3 under a
sum form: the profile `{1} + vs` scaled by `γ_h p`, with `1`, `0` and `γ_h (1 − p)`
(`capProfile_paperC_gadget`).


* `γ`: the human's discount factor `γ_h` of the paper's capability `paperC γ`
* `I`: the individual power object on the Round domain over ℝ
* `f`, `F`: the inner and the outer function of the sum form
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hsum`: the sum form `I = F(∑ f(C))` with `C = paperC γ` on the Round domain (`IPSumForm`)
* `vs`: the list of capabilities realised by R3
* `hvs`: its entries lie in `V₀`
* `p`: the probability of the gadget (`RoundModel.gadget` with `q = 0`)
* `hp0`, `hp1`: `0 ≤ p ≤ 1`

The result: `I` of human 0 at `inr 0` is
`F (f (γ p) + ∑ f (γ p vs) + (f 1 + f 0 + f (γ (1 − p))))`. -/
private theorem ip34E_val_gadget (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsum : IPSumForm (paperC γ) I (roundDomain ℝ) f F) {vs : List ℝ}
    (hvs : ∀ v ∈ vs, v ∈ gacValues (paperC γ)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    I.val ((profileModel vs (gacInv (paperC γ))).gadget .root p 0 () none)
        (RoundModel.gadgetPolicy unitPolicy ()) 0 (.inr 0) =
      F (f (γ * p) + (vs.map fun x => f (γ * p * x)).sum + (f 1 + f 0 + f (γ * (1 - p)))) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γ hγ0 hγ1
  have hA := profileModel_adm vs (gacInv (paperC γ))
  have hpq : p + 0 ≤ 1 := by linarith
  rw [hsum _ _ _ _ (gadget_adm hA .root hp0 le_rfl hpq () none), sum_goals_eq_capProfile,
    capProfile_paperC_gadget hγ0 hγ1 hA .root hp0 le_rfl hpq () none 0,
    profileModel_capProfile h2 h3 h4 h5 vs hvs]
  congr 1
  simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_coe, Multiset.sum_add,
    Multiset.sum_cons, Multiset.sum_coe, Multiset.map_zero, Multiset.sum_zero, List.map_map,
    Function.comp_def, mul_zero, add_zero, sub_zero, mul_one]
  ring

/-- `f ≥ 0` on `[0, 1]`.


* `f`: the function
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `x`: the point
* `hx`: `x ∈ [0, 1]`

The result is `0 ≤ f x`. -/
private theorem ip34E_nonneg (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f x :=
  hf0 ▸ hfm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1

/-- the sum of `f (c ·)` over a list on `[0, 1]` is non-negative, `0 ≤ c ≤ 1`.

* `f`: the function
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `c`: the factor
* `hc0`, `hc1`: `0 ≤ c ≤ 1`
* `vs`: the list
* `hvs`: its entries lie in `[0, 1]`

The result is `0 ≤ ∑_{x ∈ vs} f (c x)`. -/
private theorem ip34E_sum_nonneg (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {vs : List ℝ} (hvs : ∀ v ∈ vs, v ∈ Icc (0 : ℝ) 1) :
    0 ≤ (vs.map fun x => f (c * x)).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hvs x hx
    exact ip34E_nonneg hfm hf0 ⟨mul_nonneg hc0 this.1, by nlinarith [this.1, this.2]⟩

/-- **step 1**: the gadget with `p = c / γ_h` and `q = 0` before the root of R3, (I-RK) and the
sum form: for lists `vs`, `ws` on `V₀` and `c ∈ (0, γ_h)`, `∑ f vs < ∑ f ws` implies
`∑ f (c vs) < ∑ f (c ws)`.


* `γ`: the human's discount factor `γ_h` of the paper's capability `paperC γ`
* `I`: the individual power object on the Round domain over ℝ
* `f`, `F`: the inner and the outer function of the sum form
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hFm`: `F` is strictly increasing on the positive reals
* `hsum`: the sum form `I = F(∑ f(C))` with `C = paperC γ` on the Round domain (`IPSumForm`)
* `hRK`: (I-RK) for `I` on the Round domain (`AxiomIRK`)
* `vs`, `ws`: two lists of capabilities
* `hvs`, `hws`: their entries lie in `V₀ = gacValues (paperC γ)`
* `c`: the factor
* `hc0`, `hcγ`: `0 < c < γ`
* `hlt`: `∑ f vs < ∑ f ws`

The result is `∑_{x ∈ vs} f (c x) < ∑_{x ∈ ws} f (c x)`. -/
private theorem ip34E_scale_lt (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hFm : StrictMonoOn F (Ioi 0))
    (hsum : IPSumForm (paperC γ) I (roundDomain ℝ) f F) (hRK : AxiomIRK I (roundDomain ℝ))
    {vs ws : List ℝ} (hvs : ∀ v ∈ vs, v ∈ gacValues (paperC γ))
    (hws : ∀ w ∈ ws, w ∈ gacValues (paperC γ)) {c : ℝ} (hc0 : 0 < c) (hcγ : c < γ)
    (hlt : (vs.map f).sum < (ws.map f).sum) :
    (vs.map fun x => f (c * x)).sum < (ws.map fun x => f (c * x)).sum := by
  obtain ⟨-, -, h3, -, -, -⟩ := PaperCSatisfies γ hγ0 hγ1
  obtain ⟨p, rfl⟩ : ∃ p, c = γ * p := ⟨c / γ, (mul_div_cancel₀ c hγ0.ne').symm⟩
  have hp0 : 0 < p := pos_of_mul_pos_right hc0 hγ0.le
  have hp1 : p < 1 := by nlinarith
  have hV : ∀ {us : List ℝ}, (∀ u ∈ us, u ∈ gacValues (paperC γ)) →
      ∀ u ∈ us, u ∈ Icc (0 : ℝ) 1 := fun hus u hu => gacValues_bounds h3 (hus u hu)
  have h1 : 0 < f 1 := hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hfc : 0 ≤ f (γ * p) := ip34E_nonneg hfm hf0 ⟨by positivity, by nlinarith⟩
  have hfr : 0 ≤ f (γ * (1 - p)) := ip34E_nonneg hfm hf0 ⟨by nlinarith, by nlinarith⟩
  have hs : ∀ {us : List ℝ}, (∀ u ∈ us, u ∈ gacValues (paperC γ)) → 0 ≤ (us.map f).sum :=
    fun hus => by simpa using ip34E_sum_nonneg hfm hf0 zero_le_one le_rfl (hV hus)
  have hsc : ∀ {us : List ℝ}, (∀ u ∈ us, u ∈ gacValues (paperC γ)) →
      0 ≤ (us.map fun x => f (γ * p * x)).sum :=
    fun hus => ip34E_sum_nonneg hfm hf0 (by positivity) (by nlinarith) (hV hus)
  have e := hRK (profileModel vs (gacInv (paperC γ))) unitPolicy 0 .root () none
    (profileModel ws (gacInv (paperC γ))) unitPolicy 0 .root () none p 0 ⟨hp0, hp1, rfl⟩
    (profileModel_adm _ _) (profileModel_adm _ _)
    (RoundModel.gadget_wf _ (profileModel_wf _ _) .root hp0.le le_rfl (by linarith) () none)
    (RoundModel.gadget_wf _ (profileModel_wf _ _) .root hp0.le le_rfl (by linarith) () none)
  rw [ip34E_val_root hγ0 hγ1 hsum hvs, ip34E_val_root hγ0 hγ1 hsum hws,
    ip34E_val_gadget hγ0 hγ1 hsum hvs hp0.le hp1.le,
    ip34E_val_gadget hγ0 hγ1 hsum hws hp0.le hp1.le, hf0] at e
  have hlt' := e ((hFm.lt_iff_lt (mem_Ioi.2 (by linarith [hs hvs]))
    (mem_Ioi.2 (by linarith [hs hws]))).2 (by linarith))
  rw [hFm.lt_iff_lt (mem_Ioi.2 (by linarith [hsc hvs])) (mem_Ioi.2 (by linarith [hsc hws]))]
    at hlt'
  linarith

/-- **step 2**: the order `≤` is kept: an equality is approached by adding an entry `ε → 0` on
one side (continuity of `f` at 0).


* `γ`: the human's discount factor `γ_h` of the paper's capability `paperC γ`
* `I`: the individual power object on the Round domain over ℝ
* `f`, `F`: the inner and the outer function of the sum form
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hFm`: `F` is strictly increasing on the positive reals
* `hsum`: the sum form `I = F(∑ f(C))` with `C = paperC γ` on the Round domain (`IPSumForm`)
* `hRK`: (I-RK) for `I` on the Round domain (`AxiomIRK`)
* `vs`, `ws`: two lists of capabilities
* `hvs`, `hws`: their entries lie in `V₀ = gacValues (paperC γ)`
* `c`: the factor
* `hc0`, `hcγ`: `0 < c < γ`
* `hle`: `∑ f vs ≤ ∑ f ws`

The result is `∑_{x ∈ vs} f (c x) ≤ ∑_{x ∈ ws} f (c x)`. -/
private theorem ip34E_scale_le (hγ0 : 0 < γ) (hγ1 : γ < 1) (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hFm : StrictMonoOn F (Ioi 0))
    (hsum : IPSumForm (paperC γ) I (roundDomain ℝ) f F) (hRK : AxiomIRK I (roundDomain ℝ))
    {vs ws : List ℝ} (hvs : ∀ v ∈ vs, v ∈ gacValues (paperC γ))
    (hws : ∀ w ∈ ws, w ∈ gacValues (paperC γ)) {c : ℝ} (hc0 : 0 < c) (hcγ : c < γ)
    (hle : (vs.map f).sum ≤ (ws.map f).sum) :
    (vs.map fun x => f (c * x)).sum ≤ (ws.map fun x => f (c * x)).sum := by
  rcases hle.lt_or_eq with hlt | heq
  · exact (ip34E_scale_lt hγ0 hγ1 hfm hf0 hFm hsum hRK hvs hws hc0 hcγ hlt).le
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨-, h2, h3, -, h5, -⟩ := PaperCSatisfies γ hγ0 hγ1
  have hγ₀ := gacGap_pos h2 h3 h5
  obtain ⟨η, hη, hηf⟩ := Metric.continuousWithinAt_iff.1 (hfc 0 ⟨le_rfl, zero_le_one⟩) _
    (sub_pos.2 hcon)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (gacGap (paperC γ)) (η / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min hγ₀ (half_pos hη)
  have hεγ : ε ≤ gacGap (paperC γ) := hε ▸ min_le_left _ _
  have hεη : ε ≤ η / 2 := hε ▸ min_le_right _ _
  have hε1 : ε ≤ 1 := hεγ.trans (gacGap_lt_one h3).le
  have hfε : 0 < f ε := hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨hε0.le, hε1⟩ hε0
  have hlt := ip34E_scale_lt hγ0 hγ1 hfm hf0 hFm hsum hRK (ws := ε :: ws) hvs
    (fun w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ Or.inl ⟨hε0.le, hεγ⟩) (hws w))
    hc0 hcγ (by rw [List.map_cons, List.sum_cons, heq]; linarith)
  rw [List.map_cons, List.sum_cons] at hlt
  have hcε : c * ε ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have := hηf hcε (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    nlinarith)
  rw [Real.dist_eq, hf0, sub_zero] at this
  linarith [le_abs_self (f (c * ε))]

/-- **step 2, equalities**: `∑ f vs = ∑ f ws` implies `∑ f (c vs) = ∑ f (c ws)`.


* `γ`: the human's discount factor `γ_h` of the paper's capability `paperC γ`
* `I`: the individual power object on the Round domain over ℝ
* `f`, `F`: the inner and the outer function of the sum form
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hFm`: `F` is strictly increasing on the positive reals
* `hsum`: the sum form `I = F(∑ f(C))` with `C = paperC γ` on the Round domain (`IPSumForm`)
* `hRK`: (I-RK) for `I` on the Round domain (`AxiomIRK`)
* `vs`, `ws`: two lists of capabilities
* `hvs`, `hws`: their entries lie in `V₀ = gacValues (paperC γ)`
* `c`: the factor
* `hc0`, `hcγ`: `0 < c < γ`
* `heq`: `∑ f vs = ∑ f ws`

The result is `∑_{x ∈ vs} f (c x) = ∑_{x ∈ ws} f (c x)`. -/
private theorem ip34E_scale_eq (hγ0 : 0 < γ) (hγ1 : γ < 1) (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hFm : StrictMonoOn F (Ioi 0))
    (hsum : IPSumForm (paperC γ) I (roundDomain ℝ) f F) (hRK : AxiomIRK I (roundDomain ℝ))
    {vs ws : List ℝ} (hvs : ∀ v ∈ vs, v ∈ gacValues (paperC γ))
    (hws : ∀ w ∈ ws, w ∈ gacValues (paperC γ)) {c : ℝ} (hc0 : 0 < c) (hcγ : c < γ)
    (heq : (vs.map f).sum = (ws.map f).sum) :
    (vs.map fun x => f (c * x)).sum = (ws.map fun x => f (c * x)).sum :=
  le_antisymm (ip34E_scale_le hγ0 hγ1 hfc hfm hf0 hFm hsum hRK hvs hws hc0 hcγ heq.le)
    (ip34E_scale_le hγ0 hγ1 hfc hfm hf0 hFm hsum hRK hws hvs hc0 hcγ heq.ge)

end Model

/-- **`FirstTheoremIP34E` holds** (step T6; `notes/phase-a-gac-ip.md`, Section 6): for the EMPO
paper's capability with `γ_h ∈ (0, 1)`, the separable form, (I5a), (I7-S) and (I-RK) (or the
random version of (I6-E), which contains it) give the EMPO paper's formula (2),
`I = λ log₂ ∑ C^ζ` with `λ > 0` and `ζ > 1`, given `AdditiveOuter`.  `InvariantGeneratorScale`
is not used.  Steps 1 to 4 are `ip34E_scale_lt`, `ip34E_scale_eq`, `ip34E_mul_of_pairs` and
`ip34E_power` (`f = β x^ζ` on `(0, γ_C]`); then the outer function by T3 (`logOuter`, step 6),
`ζ > 1` by F7 (`strictConvexOn_of_logForm`, step 7), `f 1 = β` (step 5), and `LemmaV3`.


It has no parameters; the result is the claim `FirstTheoremIP34E`. -/
theorem firstTheoremIP34E : FirstTheoremIP34E := by
  intro _ hAO γ I hγ0 hγ1 hsep hI5 h7 hE
  have hRK : AxiomIRK I (roundDomain ℝ) := by
    rcases hE with hE | hE
    exacts [hE.irk, hE]
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γ hγ0 hγ1
  obtain ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ := hsep
  set γ₀ := gacGap (paperC γ)
  have hγ₀ : 0 < γ₀ := gacGap_pos h2 h3 h5
  have hγ₀1 : γ₀ < 1 := gacGap_lt_one h3
  have hα : 0 < f 1 := hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hV : ∀ x ∈ Icc 0 γ₀, x ∈ gacValues (paperC γ) := fun x hx => Or.inl hx
  -- step 6, first: the outer function
  obtain ⟨lam, hlam, -, hsum'⟩ := logOuter hAO h2 h3 h4 h5 hfc hfm hf0 hFc hFm hsum h7
  -- step 3: `f (c x) = a f x` on `[0, γ₀]` for every `c ∈ (0, γ)`
  have hmul : ∀ c, 0 < c → c < γ → ∃ a : ℝ, ∀ x ∈ Icc 0 γ₀, f (c * x) = a * f x :=
    fun c hc0 hcγ => ip34E_mul_of_pairs hγ₀ hγ₀1.le hc0.le (hcγ.trans hγ1).le hfc hfm hf0
      fun x hx y hy z hz hxyz => by
        have := ip34E_scale_eq hγ0 hγ1 hfc hfm hf0 hFm hsum hRK (vs := [x, y]) (ws := [z, z])
          (by simpa using ⟨hV x hx, hV y hy⟩) (by simpa using hV z hz) hc0 hcγ
          (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        linarith
  -- step 4: `f = β x^ζ` on `(0, γ₀]`
  obtain ⟨β, ζ, hβ, hpow⟩ := ip34E_power hγ0 hγ1.le hγ₀ hγ₀1.le hfc hfm hf0 hmul
  -- step 7: `ζ > 1`, by the strict convexity of `f / f 1` on `[0, γ₀]` at `0`, `γ₀ / 2`, `γ₀`
  have hconv := strictConvexOn_of_logForm h2 h3 h4 h5 hI5 hlam (hfc.div_const _)
    (fun x hx y hy hxy => div_lt_div_of_pos_right (hfm hx hy hxy) hα) (by simp [hf0])
    (div_self hα.ne') hsum'
  have hζ : 1 < ζ := by
    have h0m : (0 : ℝ) ∈ Icc 0 γ₀ := ⟨le_rfl, hγ₀.le⟩
    have hγm : γ₀ ∈ Icc 0 γ₀ := ⟨hγ₀.le, le_rfl⟩
    have := hconv.2 h0m hγm hγ₀.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, hf0, zero_div] at this
    rw [hpow _ ⟨by positivity, by linarith⟩, hpow _ ⟨hγ₀, le_rfl⟩,
      show 1 / 2 * γ₀ = γ₀ / 2 by ring, Real.div_rpow hγ₀.le zero_le_two] at this
    have hK : 0 < β * γ₀ ^ ζ / f 1 := by positivity
    have h2p : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos ζ
    rw [show β * (γ₀ ^ ζ / 2 ^ ζ) / f 1 = β * γ₀ ^ ζ / f 1 / 2 ^ ζ by ring,
      div_lt_iff₀ h2p] at this
    have h2 : (2 : ℝ) ^ (1 : ℝ) < 2 ^ ζ := by
      rw [Real.rpow_one]
      exact lt_of_mul_lt_mul_left (by linarith : β * γ₀ ^ ζ / f 1 * 2 < _ * 2 ^ ζ) hK.le
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).1 h2
  have hpow' : ∀ x ∈ Icc 0 γ₀, f x = β * x ^ ζ := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [hf0, Real.zero_rpow (by linarith), mul_zero]
    · exact hpow x ⟨hx0, hx.2⟩
  -- step 5: `f 1 = β`
  have hβ1 : f 1 = β := by
    obtain ⟨vs, hvs, hX⟩ := exists_list_sum_eq h2 h3 h5 hfc hfm hf0 (X := 2 * f 1) (by linarith)
    obtain ⟨c, hc⟩ : ∃ c, c = min γ γ₀ / 2 := ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ half_pos (lt_min hγ0 hγ₀)
    have hcγ : c < γ := hc ▸ (half_lt_self (lt_min hγ0 hγ₀)).trans_le (min_le_left _ _)
    have hcγ₀ : c ≤ γ₀ := hc ▸ ((half_lt_self (lt_min hγ0 hγ₀)).trans_le (min_le_right _ _)).le
    have := ip34E_scale_eq hγ0 hγ1 hfc hfm hf0 hFm hsum hRK (vs := [1]) (ws := vs)
      (by simpa using one_mem_gacValues (C := paperC γ)) (fun v hv => hV v (hvs v hv)) hc0 hcγ
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
      at this
    have hcv : ∀ v ∈ vs, f (c * v) = c ^ ζ * f v := fun v hv => by
      have hv' := hvs v hv
      rw [hpow' _ ⟨by nlinarith [hv'.1], by nlinarith [hv'.1, hv'.2]⟩, hpow' v hv',
        Real.mul_rpow hc0.le hv'.1]
      ring
    rw [List.map_congr_left hcv, List.sum_map_mul_left, hpow c ⟨hc0, hcγ₀⟩] at this
    have hcζ : 0 < c ^ ζ := Real.rpow_pos_of_pos hc0 ζ
    have : (vs.map f).sum = f 1 := by linarith
    nlinarith
  -- on `V₀`, `f x / f 1 = x ^ ζ`
  have hval : ∀ x ∈ gacValues (paperC γ), f x / f 1 = x ^ ζ := by
    rintro x (hx | hx)
    · rw [hpow' x hx, ← hβ1, mul_div_cancel_left₀ _ hα.ne']
    · rw [mem_singleton_iff.1 hx, div_self hα.ne', Real.one_rpow]
  refine ⟨lam, ζ, hlam, hζ, fun M πr h s hM => ?_⟩
  rw [hsum' M πr h s hM]
  congr 2
  exact List.map_congr_left fun g hg => hval _ (LemmaV3 h2 h3 h4 h5 hM hg s)

end SafeAgents

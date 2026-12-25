import Trial.Power.Z2MatchEndMean

/-!
# A capability changed by a function: devices for `TickZ2CDtEndMatch`

`mapGAC ψ C` is the capability with the value `ψ(C)` at every state.  A list of capabilities
realised for it with an individual power is the image under `ψ` of one realised for `C` with the
same power (`tickIPAt_mapGAC`), so that the sum form carries over (`tickIPSumForm_mapGAC`,
`tickIPSumFormPar_mapGAC`).  (I5a) does not carry over, since it speaks of sums of capabilities;
`axiomI5aTick_of_strictConvexOn` gives it for a strictly convex inner function.

Used by the disproof of `TickZ2CDtEndMatch` (`Trial/Power/Z2MatchEndNot.lean`, with `ψ`
log-periodic) and by the theorem on what holds in its place (`Trial/Power/Z2MatchEndRescale.lean`);
wave 12, second round of task S3TI.
-/

namespace SafeAgents

open Set Z2Gadget

/-- **the capability changed by a function**: the value `ψ(C)` at every state, with the discount
rule of `C`.

* `ψ`: the function
* `C`: the capability object

The result is the capability object `ψ ∘ C`. -/
def mapGAC (ψ : ℝ → ℝ) (C : GACObject ℝ) : GACObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h g x => ψ (C.val W H π h g x)

/-- **The changed capability in a situation of the Tick domain** is `ψ` of the capability.

* `ψ`: the function
* `C`: the capability object
* `σ`: the situation
* `h`, `g`, `x`: the human, the goal and the state

The result is the equality of the two values. -/
theorem capv_mapGAC (ψ : ℝ → ℝ) (C : GACObject ℝ) (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    σ.capv (mapGAC ψ C) h g x = ψ (σ.capv C h g x) := rfl

variable {ψ : ℝ → ℝ} {C : GACObject ℝ} {I : IPObject ℝ}

/-- **The realised pairs of the changed capability** are the images of those of the capability: the
list under `ψ`, the individual power unchanged.

* `ψ`, `C`, `I`: the function, the capability and the individual power (implicit)
* `m`: the list of the capabilities (implicit)
* `v`: the value of the individual power (implicit)

The result is the equivalence. -/
theorem tickIPAt_mapGAC {m : Multiset ℝ} {v : ℝ} :
    TickIPAt (mapGAC ψ C) I m v ↔ ∃ m₀, TickIPAt C I m₀ v ∧ m = m₀.map ψ := by
  constructor
  · rintro ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, hv⟩
    refine ⟨_, ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, hv⟩, ?_⟩
    rw [Multiset.map_coe, List.map_map]
    rfl
  · rintro ⟨_, ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, hv⟩, rfl⟩
    refine ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, ?_, hv⟩
    rw [Multiset.map_coe, List.map_map]
    rfl

variable {f f₀ F : ℝ → ℝ}

/-- **The sum form for the changed capability**: with an inner function `f` such that `f ∘ ψ` is
the inner function for `C`, and the same outer function.

* `ψ`, `C`, `I`: the function, the capability and the individual power (implicit)
* `f`, `f₀`, `F`: the inner function for `ψ ∘ C`, that for `C`, and the outer function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hf`: `f (ψ c) = f₀ c` for every `c`
* `hI`: the sum form for `C`

The result is the sum form of `I` for `ψ ∘ C` with `f` and `F`. -/
theorem tickIPSumForm_mapGAC (hfc : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hf : ∀ c, f (ψ c) = f₀ c) (hI : TickIPSumForm C I f₀ F) :
    TickIPSumForm (mapGAC ψ C) I f F := by
  refine ⟨hfc, hf0, hI.2.2.1, hI.2.2.2.1, fun m v hm => ?_⟩
  obtain ⟨m₀, hm₀, rfl⟩ := tickIPAt_mapGAC.1 hm
  rw [hI.2.2.2.2 m₀ v hm₀, Multiset.map_map]
  exact congrArg F (congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => (hf c).symm))

/-- **The sum form at the pairs of (I7-Z) for the changed capability**, as `tickIPSumForm_mapGAC`.

* `ψ`, `C`, `I`: the function, the capability and the individual power (implicit)
* `f`, `f₀`, `F`: the inner function for `ψ ∘ C`, that for `C`, and the outer function (implicit)
* `hf`: `f (ψ c) = f₀ c` for every `c`
* `hI`: the sum form at the pairs for `C`

The result is the sum form at the pairs of `I` for `ψ ∘ C` with `f` and `F`. -/
theorem tickIPSumFormPar_mapGAC (hf : ∀ c, f (ψ c) = f₀ c) (hI : TickIPSumFormPar C I f₀ F) :
    TickIPSumFormPar (mapGAC ψ C) I f F := by
  intro σ₁ σ₂ μ κ h x₁ r gl hA₁ hA₂ hP hh hD hnd hgl
  rw [hI σ₁ σ₂ μ κ h x₁ r gl hA₁ hA₂ hP hh hD hnd hgl]
  exact congrArg F (congrArg List.sum (List.map_congr_left fun g _ => (hf _).symm))

/-- **A strictly convex inner function gives (I5a)** on the Tick domain, if on every realised list
the capabilities are not negative and the sum under the outer function is positive: a transfer from
the smaller to the larger of two capabilities raises the sum (`Z2Gadget.spread_lt`), and the outer
function is strictly increasing there.

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function (implicit)
* `hI`: the sum form
* `hf`: `f` is strictly convex on `[0, ∞)`
* `hpos`: the condition on the realised lists

The result is (I5a). -/
theorem axiomI5aTick_of_strictConvexOn (hI : TickIPSumForm C I f F)
    (hf : StrictConvexOn ℝ (Ici 0) f)
    (hpos : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → (∀ c ∈ m, 0 ≤ c) ∧ 0 < (m.map f).sum) :
    AxiomI5aTick C I := by
  intro r x y δ v₁ v₂ hxy hδ h₁ h₂
  have p₁ := (hpos _ _ h₁).2
  obtain ⟨n₂, p₂⟩ := hpos _ _ h₂
  have hs := spread_lt hf hxy hδ (n₂ _ (Multiset.mem_cons_self _ _))
  have hlt : ((x ::ₘ y ::ₘ r).map f).sum < (((x - δ) ::ₘ (y + δ) ::ₘ r).map f).sum := by
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith
  rw [hI.2.2.2.2 _ _ h₁, hI.2.2.2.2 _ _ h₂]
  exact hI.2.2.2.1 p₁ p₂ hlt

end SafeAgents

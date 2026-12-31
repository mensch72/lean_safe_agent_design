import Trial.Power.WideMoveSufficiency

/-!
# Transport from the bridge own-rule to the continuum Move rule
-/

namespace SafeAgents.WideMoveTransport

open MeasureTheory Constrained WideGrid Set Filter
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

variable (O : WideOpen H A Ar J S Y) (m : MetricPar)
variable {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ : S → Ar → ℝ}

/-- The bridge rule has the lower-rank property needed by the generic number equations. -/
theorem bridge_lowers (hO : O.Ok) : (rule O m).Lowers id := by
  constructor
  · intro e
    exact Empty.elim e
  · intro i x hx z hz
    exact hO.move_rank i.2 x hx z hz

/-- On the behaviour's own numbers, the bridge score is the continuum Move score. -/
theorem bridge_score_eq_wideQMove (hO : O.Ok) (hζ : 0 < m.ζ) (hη : m.η ≠ 0)
    (hφ : IsBehaviour φ)
    (hu : Sound ((rule O m).numbers m Vbar VLbar φ))
    {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    (rule O m).score
        ((own O m).own x (levels m ((rule O m).numbers m Vbar VLbar φ) x))
        ((rule O m).mean m id ((rule O m).numbers m Vbar VLbar φ) x)
        ((rule O m).value m id ((rule O m).numbers m Vbar VLbar φ) x) b =
      Real.log 2 * (m.β * (O.under φ).wideQMove m Vbar VLbar x b) := by
  let R := rule O m
  let u := R.numbers m Vbar VLbar φ
  have hR : R.Lowers id := bridge_lowers O m hO
  have hpresent : ∀ k, R.present m Vbar VLbar (φ x) u (k, x) = u (k, x) :=
    fun k => (WideRule.numbers_present hO.fits hR hζ hφ k x).symm
  have hlevels : levels m (R.present m Vbar VLbar (φ x) u) x = levels m u x :=
    WideRule.levels_congr hpresent
  have hmean := WideMoveLocal.scoreMean_eq_integral (O := O) (m := m)
    (Vbar := Vbar) (VLbar := VLbar) (u := u) hO hη hu (φ x) x b
  -- The present levels in the local score identity are those of the behaviour.
  rw [hlevels] at hmean
  -- Identify the integral with `moveMeanAt` on the metric numbers.
  have hintegral :
      (∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
          O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar (φ x) h x (ofMetric u)) +
        expFactor m.ωr (O.dur b x z) * u (.inl none, O.next x z)) ∂O.vol x) =
        O.moveMeanAt m id (O.numbers m Vbar VLbar φ) x b := by
    unfold WideOpen.moveMeanAt
    simp only [hx, ite_false]
    apply integral_congr_ae
    filter_upwards [] with z
    have hcount : (fun h => O.countAt (O.densAt m) id Vbar (φ x) h x (ofMetric u)) =
        (fun h => O.numbers m Vbar VLbar φ (some h, x)) := by
      funext h
      have hh := hpresent (.inl (some h))
      exact hh.trans (WideMoveBridge.numbers_inl O m Vbar VLbar φ (some h) x)
    rw [hcount]
    rw [show u (.inl none, O.next x z) = O.numbers m Vbar VLbar φ (none, O.next x z) from
      WideMoveBridge.numbers_inl O m Vbar VLbar φ none (O.next x z)]
    rfl
  -- Unfold only the bridge score; the remaining expression is exactly `hmean`.
  change Real.log 2 * (m.β * levelL m.η (
    (own O m).own x (levels m u x) () * R.mean m id u x (false, b) +
      R.mean m id u x (true, b))) = _
  rw [hmean, hintegral]
  rw [WideOpen.wideQMove_eq_levelL_moveMeanAt_numbers O m Vbar VLbar hx b]

/-- The bridge own-law is the continuum Move law on sound own numbers away from terminal states. -/
theorem ownLaw_eq_widePiMove (hO : O.Ok) (hζ : 0 < m.ζ) (hη : m.η ≠ 0)
    (hφ : IsBehaviour φ)
    (hu : Sound ((rule O m).numbers m Vbar VLbar φ))
    {x : S} (hx : x ∉ O.terminal) :
    (rule O m).ownLaw (own O m) m
        (levels m ((rule O m).numbers m Vbar VLbar φ) x)
        ((rule O m).numbers m Vbar VLbar φ) x =
      (O.under φ).widePiMove m Vbar VLbar x := by
  unfold WideRule.ownLaw
  rw [WideMoveBridge.widePiMove_eq_expLaw]
  congr 1
  funext c
  exact bridge_score_eq_wideQMove O m hO hζ hη hφ hu hx c

/-- The one-state `moveStepRule` equation is the soft Move law, together with its law proof. -/
theorem moveSolvesAt_iff_widePiMove (ψ : S → Ar → ℝ) (x : S) :
    (O.moveStepRule m Vbar VLbar).SolvesAt ψ x ↔
      ψ x ∈ Constrained.lawsOn (Finset.univ.toList : List Ar) ∧
        ψ x = (O.under ψ).widePiMove m Vbar VLbar x := by
  constructor
  · intro h
    have hsoft : ∀ a, ψ x a = softRule Finset.univ m.β
        ((O.under ψ).wideQMove m Vbar VLbar x) a :=
      (WideOpen.softRule_iff_lawsOn (Finset.univ_nonempty) m.β
        ((O.under ψ).wideQMove m Vbar VLbar x) (ψ x)).2 h
    exact ⟨h.1, funext hsoft⟩
  · rintro ⟨hlaw, heq⟩
    have hsoft : ∀ a, ψ x a = softRule Finset.univ m.β
        ((O.under ψ).wideQMove m Vbar VLbar x) a := by
      intro a
      rw [heq]
      rfl
    exact (WideOpen.softRule_iff_lawsOn (Finset.univ_nonempty) m.β
      ((O.under ψ).wideQMove m Vbar VLbar x) (ψ x)).1 hsoft

/-- The bridge picking criterion at a changed present choice is the continuum present power. -/
theorem bridge_crit_eq_movePower (hO : O.Ok) (hζ : 0 < m.ζ)
    {ψ : S → Ar → ℝ} (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    {x : S} (hlower : ∀ y, O.rank y < O.rank x → ψ y = φ y) :
    levelP m.ξ O.humans (fun h => levels m
      ((rule O m).present m Vbar VLbar (ψ x)
        ((rule O m).numbers m Vbar VLbar φ)) x (.inl (some h))) =
      O.movePower m Vbar ψ x := by
  have hR : (rule O m).Lowers id := bridge_lowers O m hO
  have hchange := WideRule.numbers_change (R := rule O m)
    (Vbar := Vbar) (VLbar := VLbar) (φ := φ) (φ' := ψ) (x := x)
    hO.fits hR hζ hφ hψ hlower
  have hlevels : levels m ((rule O m).present m Vbar VLbar (ψ x)
      ((rule O m).numbers m Vbar VLbar φ)) x =
      levels m ((rule O m).numbers m Vbar VLbar ψ) x :=
    WideRule.levels_congr fun k => (hchange k).symm
  rw [hlevels, WideOpen.movePower_eq_levelP_numbers O m Vbar VLbar (φ := ψ) x]
  apply congrArg (levelP m.ξ O.humans)
  funext h
  change levelI m.ζ ((rule O m).numbers m Vbar VLbar ψ (.inl (some h), x)) =
    levelI m.ζ (O.numbers m Vbar VLbar ψ (some h, x))
  exact congrArg (levelI m.ζ) (WideMoveBridge.numbers_inl O m Vbar VLbar ψ (some h) x)

/-- A behaviour following the bridge own-rule follows the continuum Move rule. -/
theorem followsMove_of_followsOwn (hO : O.Ok) (hζ : 0 < m.ζ) (hη : m.η ≠ 0)
    (hφ : IsBehaviour φ)
    (hu : Sound ((rule O m).numbers m Vbar VLbar φ))
    (h : (rule O m).FollowsOwn (own O m) m Vbar VLbar φ) :
    O.FollowsMove m Vbar VLbar φ := by
  refine ⟨hφ, fun x hx b => ?_⟩
  rw [h.2 x hx]
  unfold WideRule.ownLaw
  rw [WideMoveBridge.widePiMove_eq_expLaw]
  congr 1
  funext c
  exact bridge_score_eq_wideQMove O m hO hζ hη hφ hu hx c

end SafeAgents.WideMoveTransport

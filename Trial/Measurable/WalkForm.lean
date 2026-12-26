import Trial.Measurable.Agree
import Trial.Measurable.ProofsValue

/-!
# A continuous example: a person rides on a line (Checkpoint 7), the model

States `((k, s), p)`: the stage `k`, the vehicle `s` (slow or fast) and the position `p ∈ ℝ`.

* Stage 2: the robot chooses the vehicle, at once.
* Stage 1: the person rides from `p` with the speed `v s` until a bell rings, after an
  exponential time `τ` of rate `Λ`, at `p + v s τ`. Then the person chooses: to get off there, or to
  be taken to the position 0.
* Stage 0: the end.

The ride has a point law given the move, `(y − p)/v s`, so the wait is read off the state. This file
has the form and the recursion of its linear values (`value_step`, `value_end`); `WalkPower.lean`
computes the power quantities. **Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.WalkExample

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- the signature: the players are the robot (`false`) and the person (`true`), each with one type
of event and two actions. -/
def sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind _ := .player
  owner e := e
  menu _ _ := [false, true]

/-- there are countably many types of events -/
instance : Countable sig.E := inferInstanceAs (Countable Bool)
/-- there are countably many actions -/
instance : Countable sig.A := inferInstanceAs (Countable Bool)

/-- the states `((stage, vehicle), position)` -/
abbrev St : Type := (Fin 3 × Bool) × ℝ

variable (Λ : ℝ) (v : Bool → ℝ)

/-- the draw after the time `q.2` from the state `q.1`: the robot's choice at stage 2, else the bell
at the position then reached. `v`: the speeds.

* `v`: a number for each of the two cases
* `q`: an element of `WalkExample.St × NNReal` -/
def draw (q : St × ℝ≥0) : sig.E × St :=
  if q.1.1.1 = 2 then (false, q.1) else (true, (q.1.1, q.1.2 + v q.1.1.2 * q.2))

/-- the state after the event `e` at the pre-event state `q.1` with the action `q.2`

* `e`: an element of `WalkExample.sig.E`
* `q`: an element of `WalkExample.St × WalkExample.sig.A` -/
def landing (e : sig.E) (q : St × sig.A) : St :=
  cond (e : Bool) ((0, q.1.1.2), cond (q.2 : Bool) q.1.2 0) ((1, q.2), q.1.2)

/-- the pre-event draw is measurable in the state and the time. `v`: the speeds.

* `v`: a number for each of the two cases -/
theorem measurable_draw : Measurable (draw v) := by
  have hv : Measurable v := .of_discrete
  have hs : MeasurableSet {q : St × ℝ≥0 | q.1.1.1 = 2} :=
    measurable_fst.fst.fst (measurableSet_singleton 2)
  exact Measurable.ite hs (measurable_const.prodMk measurable_fst) (measurable_const.prodMk
    (measurable_fst.fst.prodMk (measurable_fst.snd.add
      ((hv.comp measurable_fst.fst.snd).mul measurable_snd.coe_nnreal_real))))

/-- for one type of event the landing is measurable in the state and the action. `e`: the type.

* `e`: an element of `WalkExample.sig.E` -/
theorem measurable_landing (e : sig.E) : Measurable (landing e) := by
  cases e
  · exact (measurable_const.prodMk measurable_snd).prodMk measurable_fst.snd
  · have hc : Measurable fun q : St × sig.A => cond (q.2 : Bool) q.1.2 0 :=
      measurable_from_prod_countable_left fun a => by
        cases a
        · exact measurable_const
        · exact measurable_snd
    exact (measurable_const.prodMk measurable_fst.fst.snd).prodMk hc

/-- the landing under a rule is measurable in the event. `act`: the action at each type of event.

* `act`: a map of the two cases -/
theorem measurable_landing_act (act : Bool → Bool) :
    Measurable fun q : sig.E × St => landing q.1 (q.2, act q.1) :=
  measurable_from_prod_countable_right fun e => by
    show Measurable fun y : St => landing e (y, act e)
    exact (measurable_landing e).comp (measurable_id.prodMk measurable_const)

/-- the states at which the ride has ended form a measurable set -/
theorem measurableSet_end : MeasurableSet {x : St | x.1.1 = 0} :=
  measurable_fst.fst (measurableSet_singleton 0)

/-- **the form of the ride**. `Λ`: the rate of the bell; `v`: the speeds of the two vehicles. The
bell is a waypoint, the robot's choice is not.

* `Λ`: a bound for the intensity of events
* `v`: a number for each of the two cases -/
noncomputable def form : KernelForm sig St (ProbabilityMeasure ℝ≥0) where
  info _ _ := ()
  pre := Kernel.piecewise measurableSet_end 0
    ((Kernel.id ×ₖ Kernel.const St (expWait Λ)).map (draw v))
  land e := Kernel.deterministic (landing e) (measurable_landing e)
  hold m := ProbabilityMeasure.fixedWait
    (cond (m.e : Bool) ((m.y.2 - m.src.2) / v m.src.1.2) 0).toNNReal
  wp e _ := e
  rank x := x.1.1

/-- the behaviour that plays the action `act e` at the event `e`

* `act`: a map of the two cases -/
noncomputable def play (act : Bool → Bool) : StatePolicy sig St ℝ := fun e _ => FinDist.pure (act e)

/-- the move from `x` after the time `τ` under the actions `act`

* `v`: a number for each of the two cases
* `act`: a map of the two cases
* `x`: a state of the example
* `τ`: a number, not negative -/
def mv (act : Bool → Bool) (x : St) (τ : ℝ≥0) : Move sig St :=
  ⟨x, (draw v (x, τ)).1, (draw v (x, τ)).2, act (draw v (x, τ)).1,
    landing (draw v (x, τ)).1 ((draw v (x, τ)).2, act (draw v (x, τ)).1)⟩

variable {Λ v}

/-- before the end the next event comes after an exponential time. `Λ`: the rate of the bell, `hΛ`:
positive; `v`: the speeds; `x`: the state, `hx`: it is not at the stage 0.

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `x`: a state of the example (implicit)
* `hΛ`, `hx`: `0 < Λ`; `x.1.1 ≠ 0` -/
theorem pre_live (hΛ : 0 < Λ) {x : St} (hx : x.1.1 ≠ 0) :
    (form Λ v).pre x = (expWait Λ).map fun τ => draw v (x, τ) := by
  have := isProbabilityMeasure_expWait hΛ
  show Kernel.piecewise measurableSet_end 0 _ x = _
  rw [Kernel.piecewise_apply, ite_eq_right (by simpa using hx),
    Kernel.map_apply _ (measurable_draw v), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (measurable_draw v) measurable_prodMk_left]
  rfl

/-- at the end no event comes. `Λ`, `v`: the rate and the speeds; `x`: the state, `hx`: it is at the
stage 0.

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `x`: a state of the example (implicit)
* `hx`: `x.1.1 = 0` -/
theorem pre_end {x : St} (hx : x.1.1 = 0) : (form Λ v).pre x = 0 := by
  show Kernel.piecewise measurableSet_end 0 _ x = _
  rw [Kernel.piecewise_apply, ite_eq_left (by simpa using hx)]
  rfl

/-- the landings are countable sums of finite kernels. `e`: the type of the event.

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `e`: an element of `WalkExample.sig.E` -/
instance (e : sig.E) : IsSFiniteKernel ((form Λ v).land e) :=
  inferInstanceAs (IsSFiniteKernel (Kernel.deterministic (landing e) (measurable_landing e)))

/-- the move is measurable in the time of the bell. `act`: the action at each type of event; `x`:
the state.

* `v`: a number for each of the two cases (implicit)
* `act`: a map of the two cases
* `x`: a state of the example -/
theorem measurable_mv (act : Bool → Bool) (x : St) : Measurable (mv v act x) := by
  have hd : Measurable fun τ : ℝ≥0 => draw v (x, τ) :=
    (measurable_draw v).comp measurable_prodMk_left
  have hl := measurable_landing_act act
  have ha : Measurable fun q : sig.E × St => act q.1 := (Measurable.of_discrete (f := act)).comp
    measurable_fst
  exact Move.measurable_ofTuple.comp (measurable_const.prodMk (hd.fst.prodMk (hd.snd.prodMk
    ((ha.comp hd).prodMk (hl.comp hd)))))

/-- the law of one move before the end: the image of the exponential time

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `act`: a map of the two cases
* `x`: a state of the example (implicit)
* `hΛ`, `hx`: `0 < Λ`; `x.1.1 ≠ 0` -/
theorem moveLaw_live (hΛ : 0 < Λ) (act : Bool → Bool) {x : St} (hx : x.1.1 ≠ 0) :
    (form Λ v).moveLaw (play act) x = (expWait Λ).map (mv v act x) := by
  have hp : IsSFiniteKernel (form Λ v).pre := by
    have := isProbabilityMeasure_expWait hΛ
    unfold form
    infer_instance
  have hd : Measurable fun τ : ℝ≥0 => draw v (x, τ) :=
    (measurable_draw v).comp measurable_prodMk_left
  have ha : Measurable fun q : sig.E × St => act q.1 := (Measurable.of_discrete (f := act)).comp
    measurable_fst
  have hl := Move.measurable_ofTuple.comp ((measurable_const (a := x)).prodMk
    (measurable_fst.prodMk (measurable_snd.prodMk (ha.prodMk (measurable_landing_act act)))))
  have hm : (play act).MeasurableIn := fun _ _ => measurable_const
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [KernelForm.lintegral_moveLaw _ _ _ hf, pre_live hΛ hx, lintegral_map hf (measurable_mv act x)]
  have h2 : ∀ p : sig.E × St, ∫⁻ a, ∫⁻ x', f ⟨x, p.1, p.2, a, x'⟩ ∂((form Λ v).land p.1 (p.2, a))
      ∂((play act).toKernel p) = f ⟨x, p.1, p.2, act p.1, landing p.1 (p.2, act p.1)⟩ := fun p => by
    have e1 : (play act).toKernel p = (Meas.pure (act p.1) : Meas ℝ sig.A).toMeasure := by
      rw [StatePolicy.toKernel_apply hm]
      exact congrArg Meas.toMeasure (FinDist.toFinsupp_pure (act p.1))
    rw [e1]
    refine (Meas.lintegral_toMeasure_pure (α := sig.A) (act p.1) (fun a =>
      ∫⁻ x', f ⟨x, p.1, p.2, a, x'⟩ ∂((form Λ v).land p.1 (p.2, a)))).trans ?_
    show ∫⁻ x', _ ∂(Measure.dirac (landing p.1 (p.2, act p.1))) = _
    exact lintegral_dirac' _ (hf.comp (Move.measurable_ofTuple.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))))))
  simp only [h2]
  exact lintegral_map (hf.comp hl) hd

/-- every rule takes available actions. `act`: the action at each type of event.

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `act`: a map of the two cases -/
theorem onMenu (act : Bool → Bool) : (form Λ v).OnMenu (play act) := fun _ _ a _ =>
  (by decide : ∀ b : Bool, b ∈ [false, true]) a

/-- every move lowers the stage. `hΛ`: the rate of the bell is positive.

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `hΛ`: `0 < Λ` -/
theorem rankLaw (hΛ : 0 < Λ) : (form Λ v).RankLaw := fun x => by
  by_cases hx : x.1.1 = 0
  · rw [pre_end hx]
    exact ae_zero ▸ Filter.eventually_bot
  · have hd : Measurable fun τ : ℝ≥0 => draw v (x, τ) :=
      (measurable_draw v).comp measurable_prodMk_left
    have h1 : ∀ᵐ p ∂((form Λ v).pre x), (p.1 : Bool) = false → x.1.1 = 2 := by
      rw [pre_live hΛ hx]
      refine (ae_map_iff hd.aemeasurable (measurable_fst (.of_discrete
        (s := {e : sig.E | (e : Bool) = false → x.1.1 = 2})))).2 (ae_of_all _ fun τ h => ?_)
      by_contra h2
      simp [draw, h2] at h
    refine h1.mono fun p hp a _ => ?_
    show ∀ᵐ x' ∂(Measure.dirac (landing p.1 (p.2, a))), ((x'.1.1 : Fin 3) : ℕ) < (x.1.1 : ℕ)
    refine (ae_dirac_iff (measurable_fst.fst (.of_discrete
      (s := {k : Fin 3 | (k : ℕ) < (x.1.1 : ℕ)})))).2 ?_
    obtain ⟨e, y⟩ := p
    cases e
    · rw [hp rfl]
      show (1 : ℕ) < 2
      norm_num
    · exact Fin.pos_iff_ne_zero.2 hx

/-- **the values at the end** are the given ones

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `act`: a map of the two cases
* `w`, `cm`, `κ`: a number for each move
* `cont`: a number for each state
* `x`: a state of the example (implicit)
* `hΛ`, `hx`: `0 < Λ`; `x.1.1 = 0` -/
theorem value_end (hΛ : 0 < Λ) (act : Bool → Bool) (w cm κ : Move sig St → ℝ) (cont : St → ℝ)
    {x : St} (hx : x.1.1 = 0) : (form Λ v).linValue w (play act) cm κ cont x = cont x := by
  have hp : IsSFiniteKernel (form Λ v).pre := by
    have := isProbabilityMeasure_expWait hΛ
    unfold form
    infer_instance
  have h0 : (form Λ v).moveLaw (play act) x = 0 := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [KernelForm.lintegral_moveLaw _ _ _ hf, pre_end hx]
    simp
  rw [KernelForm.linValue_eq _ (rankLaw hΛ) (onMenu act)
    ((Measurable.of_discrete (f := fun k : Fin 3 => (k : ℕ))).comp measurable_fst.fst), h0,
    integral_zero_measure, add_zero, ite_eq_left (show (form Λ v).IsTerminal x from pre_end hx)]

/-- **the recursion before the end**: one integral over the exponential time

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `act`: a map of the two cases
* `w`, `cm`, `κ`: a number for each move (implicit)
* `cont`: a number for each state (implicit)
* `x`: a state of the example (implicit)
* `hΛ`, `hw`, `hc`, `hk`: `0 < Λ`; `Measurable w`; `Measurable cm`; `Measurable κ`
* `hn`, `hx`: `Measurable cont`; `x.1.1 ≠ 0` -/
theorem value_step (hΛ : 0 < Λ) (act : Bool → Bool) {w cm κ : Move sig St → ℝ} {cont : St → ℝ}
    (hw : Measurable w) (hc : Measurable cm) (hk : Measurable κ) (hn : Measurable cont) {x : St}
    (hx : x.1.1 ≠ 0) : (form Λ v).linValue w (play act) cm κ cont x
      = ∫ τ, w (mv v act x τ) * (cm (mv v act x τ) + κ (mv v act x τ)
        * (form Λ v).linValue w (play act) cm κ cont (mv v act x τ).dst) ∂(expWait Λ) := by
  have hr : Measurable (form Λ v).rank :=
    (Measurable.of_discrete (f := fun k : Fin 3 => (k : ℕ))).comp measurable_fst.fst
  have hV := (form Λ v).measurable_linValue_of_rank hr (play act) hw hc hk hn
  have ht : ¬ (form Λ v).IsTerminal x := fun h => by
    have := isProbabilityMeasure_expWait hΛ
    have h1 := pre_live (v := v) hΛ hx
    rw [show (form Λ v).pre x = 0 from h] at h1
    have h2 := congrArg (fun μ => μ Set.univ) h1
    simp at h2
  rw [KernelForm.linValue_eq _ (rankLaw hΛ) (onMenu act) hr, ite_eq_right ht, zero_add,
    moveLaw_live hΛ act hx, integral_map (measurable_mv act x).aemeasurable]
  · rfl
  · exact (hw.mul (hc.add (hk.mul (hV.comp Move.measurable_dst)))).aestronglyMeasurable

end SafeAgents.WalkExample

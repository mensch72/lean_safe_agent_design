import SafeAgents.Measurable.Form
import SafeAgents.Analyst.Interp
import Trial.Measurable.ProofsValue

/-!
# Interpretation maps with a measurable reality (P13, measurable-reality half)

The analyst's interpretation maps (`InterpMap`) were first stated for the finite forms of
`EventGameForm`. This file states and proves the exactness half for the measurable layer of
`SafeAgents/Measurable/Form.lean`: a reality and a model that are both measurable forms
(`KernelForm`), with a measurable state map, and a map that carries the closed law of one move,
carry the linear metrics and the goal-attainment capabilities of the two forms. The results are
`InterpMap.KCommutes.linValue_eq` and `InterpMap.KCommutes.gac_eq`.

A measurable state map induces a measurable move map (`measurable_move`).
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory

namespace InterpMap

variable {S S' : GameSig} {X X' D : Type}
  [MeasurableSpace X] [MeasurableSpace X']

/-- the move map of an interpretation map is measurable when its state map is measurable

* `S`, `S'`: the signatures of reality and of the model
* `X`, `X'`: the states of reality and of the model
* `[MeasurableSpace X]`, `[MeasurableSpace X']`: their σ-algebras
* `φ`: the interpretation map
* `h`: the state map `φ.st` is measurable

The result is `Measurable φ.move`. -/
theorem measurable_move (φ : InterpMap S S' X X') (h : Measurable φ.st) :
    Measurable φ.move := by
  -- `Move.map` is `Move.ofTuple` on the five components
  have h1 : Measurable fun m : Move S X => φ.st m.src := h.comp Move.measurable_src
  have h2 : Measurable fun m : Move S X => φ.E m.e :=
    (Measurable.of_discrete (f := φ.E)).comp Move.measurable_e
  have h3 : Measurable fun m : Move S X => φ.st m.y := h.comp Move.measurable_y
  have h4 : Measurable fun m : Move S X => φ.A m.a :=
    (Measurable.of_discrete (f := φ.A)).comp Move.measurable_a
  have h5 : Measurable fun m : Move S X => φ.st m.dst := h.comp Move.measurable_dst
  have hcomp : Measurable fun m : Move S X =>
      (φ.st m.src, φ.E m.e, φ.st m.y, φ.A m.a, φ.st m.dst) :=
    h1.prod (h2.prod (h3.prod (h4.prod h5)))
  have hfun : φ.move = fun m : Move S X => Move.ofTuple
      (φ.st m.src, φ.E m.e, φ.st m.y, φ.A m.a, φ.st m.dst) := by
    funext m
    rfl
  rw [hfun]
  exact Move.measurable_ofTuple.comp hcomp

/-- **the interpretation map commutes with the closed measurable dynamics**: under the two
policies, the law of one move of the model at the image of a real state is the image of the law
of one move of reality, the terminal flags agree and the waypoint flags agree.

* `S`, `S'`: the signatures of reality and of the model
* `X`, `X'`: the states of reality and of the model
* `D`: the laws of waiting times
* `[MeasurableSpace X]`, `[MeasurableSpace X']`: their σ-algebras
* `φ`: the interpretation map
* `G`, `σ`: reality and its policy
* `G'`, `σ'`: the model and its policy

The result is a proposition, the conjunction of the fields below. -/
structure KCommutes [Countable S.E] [Countable S.A] [Countable S'.E] [Countable S'.A]
    (φ : InterpMap S S' X X') (G : KernelForm S X D)
    (σ : StatePolicy S X ℝ) (G' : KernelForm S' X' D)
    (σ' : StatePolicy S' X' ℝ) : Prop where
  /-- the state map is measurable -/
  st_meas : Measurable φ.st
  /-- the law of one move is carried -/
  law : ∀ x, G'.moveLaw σ' (φ.st x) = (G.moveLaw σ x).map φ.move
  /-- a state and its image are both terminal or both not terminal -/
  term : ∀ x, G'.IsTerminal (φ.st x) ↔ G.IsTerminal x
  /-- the waypoint flags agree -/
  wp : ∀ e y, G'.wp (φ.E e) (φ.st y) = G.wp e y

/-- **exactness of a linear metric with a measurable reality**: if the interpretation map
commutes with the closed measurable dynamics, the data of the metric agree along the map, both
models obey their rank laws and the data of the model are measurable, then the model's linear
metric at the image of a state equals reality's linear metric at the state. The scalar metric is
the one of `KernelForm.linValue` over `ℝ`.

* `S`, `S'`: the signatures of reality and of the model
* `X`, `X'`: the states of reality and of the model
* `D`: the laws of waiting times
* `[MeasurableSpace X]`, `[MeasurableSpace X']`: their σ-algebras
* `[Countable S.E]`, `[Countable S.A]`: reality's event types and actions are countable
* `[Countable S'.E]`, `[Countable S'.A]`: the model's event types and actions are countable
* `φ`: the interpretation map
* `G`, `σ`: reality and its policy
* `G'`, `σ'`: the model and its policy
* `[IsSFiniteKernel G.landKernel]`, `[IsSFiniteKernel G'.landKernel]`: the landing kernels are
  s-finite
* `h`: the map commutes with the closed dynamics (`KCommutes`)
* `hG`, `hG'`: the rank laws of reality and of the model
* `hσ`, `hσ'`: the policies choose from the menus
* `hr`, `hr'`: the rank functions are measurable
* `w`, `w'`: the weights of the moves
* `cm`, `cm'`: the contributions of the moves
* `κ`, `κ'`: the continuation factors
* `cont`, `cont'`: the values at terminal states
* `hw`, `hcm`, `hκ`, `hcont`: the metric data agree along the map
* `hw'`, `hcm'`, `hκ'`, `hcont'`: the metric data of the model are measurable
* `x`: a state of reality

The result is `G'.linValue w' σ' cm' κ' cont' (φ.st x) = G.linValue w σ cm κ cont x`. -/
theorem KCommutes.linValue_eq
    [Countable S.E] [Countable S.A] [Countable S'.E] [Countable S'.A]
    {φ : InterpMap S S' X X'} {G : KernelForm S X D} {σ : StatePolicy S X ℝ}
    {G' : KernelForm S' X' D} {σ' : StatePolicy S' X' ℝ}
    [IsSFiniteKernel G.landKernel] [IsSFiniteKernel G'.landKernel]
    (h : φ.KCommutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : G.OnMenu σ) (hσ' : G'.OnMenu σ') (hr : Measurable G.rank)
    (hr' : Measurable G'.rank) {w : Move S X → ℝ} {w' : Move S' X' → ℝ}
    {cm : Move S X → ℝ} {cm' : Move S' X' → ℝ} {κ : Move S X → ℝ} {κ' : Move S' X' → ℝ}
    {cont : X → ℝ} {cont' : X' → ℝ}
    (hw : ∀ m, w' (φ.move m) = w m) (hcm : ∀ m, cm' (φ.move m) = cm m)
    (hκ : ∀ m, κ' (φ.move m) = κ m) (hcont : ∀ x, cont' (φ.st x) = cont x)
    (hw' : Measurable w') (hcm' : Measurable cm') (hκ' : Measurable κ')
    (hcont' : Measurable cont') (x : X) :
    G'.linValue w' σ' cm' κ' cont' (φ.st x) = G.linValue w σ cm κ cont x := by
  classical
  set V' := G'.linValue w' σ' cm' κ' cont' with hV'
  have hV'm : Measurable V' :=
    G'.measurable_linValue_of_rank hr' σ' hw' hcm' hκ' hcont'
  have hmove : Measurable φ.move := measurable_move φ h.st_meas
  have hstep : ∀ x, V' (φ.st x) = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m • (cm m + κ m • V' (φ.st m.dst)) ∂(G.moveLaw σ x) := by
    intro x
    rw [hV', G'.linValue_eq hG' hσ' hr' w' cm' κ' cont' (φ.st x)]
    have hterm : (if G'.IsTerminal (φ.st x) then cont' (φ.st x) else 0) =
        (if G.IsTerminal x then cont x else 0) := by
      by_cases hx : G.IsTerminal x
      · have hx' : G'.IsTerminal (φ.st x) := (h.term x).2 hx
        simp [hx, hx', hcont x]
      · have hx' : ¬ G'.IsTerminal (φ.st x) := fun hh => hx ((h.term x).1 hh)
        simp [hx, hx']
    rw [hterm]
    congr 1
    have hlaw := h.law x
    rw [hlaw]
    have hFm : Measurable fun m' : Move S' X' =>
        w' m' • (cm' m' + κ' m' • V' m'.dst) :=
      hw'.smul (hcm'.add (hκ'.smul (hV'm.comp Move.measurable_dst)))
    rw [integral_map hmove.aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    have hdst : (φ.move m).dst = φ.st m.dst := rfl
    simp only [hw m, hcm m, hκ m, hdst, V']
  have hfun : (fun x => V' (φ.st x)) = G.linValue w σ cm κ cont :=
    G.linValue_unique hG hσ hr w cm κ cont (fun x => V' (φ.st x)) hstep
  exact congrFun hfun x


/-- **the hit set is measurable** when the waypoint flags and the goal are measurable

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.E]`: the event types are countable
* `G`: the measurable form
* `hwp`: the waypoint flag of every event type is measurable in the pre-event state
* `g`: the goal, as its indicator
* `hg`: `g` is measurable

The result is `MeasurableSet {m : Move S X | G.hit g m = true}`. -/
theorem measurableSet_hit [Countable S.E] (G : KernelForm S X D)
    (hwp : ∀ e, Measurable (G.wp e)) {g : X → Bool} (hg : Measurable g) :
    MeasurableSet {m : Move S X | G.hit g m = true} := by
  have hwp' : Measurable fun p : S.E × X => G.wp p.1 p.2 :=
    measurable_from_prod_countable_right fun e => hwp e
  have he : Measurable fun m : Move S X => m.e := Move.measurable_e
  have hy : Measurable fun m : Move S X => m.y := Move.measurable_y
  have h1 : Measurable fun m : Move S X => G.wp m.e m.y := by
    simpa [Function.comp_def] using hwp'.comp (Measurable.prodMk he hy)
  have h2 : Measurable fun m : Move S X => g m.dst := hg.comp Move.measurable_dst
  have hset : {m : Move S X | G.hit g m = true} =
      {m : Move S X | G.wp m.e m.y = true} ∩ {m : Move S X | g m.dst = true} := by
    ext m
    exact Bool.and_eq_true_iff
  rw [hset]
  exact (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))

/-- **exactness of goal-attainment capability with a measurable reality**: if the interpretation
map commutes with the closed measurable dynamics, the weights, terminal values and goals agree
along the map, the weight of the model is measurable, and the model's waypoint flags and goal
are measurable, then the goal-attainment capability of the model at the image of a state equals
that of reality.

* `S`, `S'`: the signatures of reality and of the model
* `X`, `X'`: the states of reality and of the model
* `D`: the laws of waiting times
* `[MeasurableSpace X]`, `[MeasurableSpace X']`: their σ-algebras
* `[Countable S.E]`, `[Countable S.A]`: reality's event types and actions are countable
* `[Countable S'.E]`, `[Countable S'.A]`: the model's event types and actions are countable
* `φ`: the interpretation map
* `G`, `σ`: reality and its policy
* `G'`, `σ'`: the model and its policy
* `[IsSFiniteKernel G.landKernel]`, `[IsSFiniteKernel G'.landKernel]`: the landing kernels are
  s-finite
* `h`: the map commutes with the closed dynamics (`KCommutes`)
* `hG`, `hG'`: the rank laws of reality and of the model
* `hσ`, `hσ'`: the policies choose from the menus
* `hr`, `hr'`: the rank functions are measurable
* `w`, `w'`: the weights of the moves
* `cont`, `cont'`: the values at terminal states
* `g`, `g'`: the goals of reality and of the model
* `hw`, `hcont`, `hg`: the weights, terminal values and goals agree along the map
* `hw'`: the weight of the model is measurable
* `hcont'`: the terminal value of the model is measurable
* `hwp'`: the waypoint flags of the model are measurable
* `hg'`: the goal of the model is measurable
* `x`: a state of reality

The result is `G'.gac w' σ' g' cont' (φ.st x) = G.gac w σ g cont x`. -/
theorem KCommutes.gac_eq
    [Countable S.E] [Countable S.A] [Countable S'.E] [Countable S'.A]
    {φ : InterpMap S S' X X'} {G : KernelForm S X D} {σ : StatePolicy S X ℝ}
    {G' : KernelForm S' X' D} {σ' : StatePolicy S' X' ℝ}
    [IsSFiniteKernel G.landKernel] [IsSFiniteKernel G'.landKernel]
    (h : φ.KCommutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : G.OnMenu σ) (hσ' : G'.OnMenu σ') (hr : Measurable G.rank)
    (hr' : Measurable G'.rank) {w : Move S X → ℝ} {w' : Move S' X' → ℝ}
    {cont : X → ℝ} {cont' : X' → ℝ} {g : X → Bool} {g' : X' → Bool}
    (hw : ∀ m, w' (φ.move m) = w m) (hcont : ∀ x, cont' (φ.st x) = cont x)
    (hg : ∀ x, g' (φ.st x) = g x) (hw' : Measurable w') (hcont' : Measurable cont')
    (hwp' : ∀ e, Measurable (G'.wp e)) (hg' : Measurable g') (x : X) :
    G'.gac w' σ' g' cont' (φ.st x) = G.gac w σ g cont x := by
  have hhit : ∀ m : Move S X, G'.hit g' (φ.move m) = G.hit g m := by
    intro m
    simp [KernelForm.hit, InterpMap.move, Move.map, h.wp m.e m.y, hg m.dst]
  have hset := measurableSet_hit G' hwp' hg'
  have hcm' : Measurable fun m' : Move S' X' =>
      if G'.hit g' m' then (1 : ℝ) else 0 :=
    Measurable.ite hset measurable_const measurable_const
  have hκ' : Measurable fun m' : Move S' X' =>
      if G'.hit g' m' then (0 : ℝ) else 1 :=
    Measurable.ite hset measurable_const measurable_const
  have hbelow : G'.gacBelow w' σ' g' cont' (φ.st x) = G.gacBelow w σ g cont x := by
    unfold KernelForm.gacBelow
    refine KCommutes.linValue_eq h hG hG' hσ hσ' hr hr'
      (w := w) (w' := w') (cm := fun m => if G.hit g m then (1 : ℝ) else 0)
      (cm' := fun m' => if G'.hit g' m' then (1 : ℝ) else 0)
      (κ := fun m => if G.hit g m then (0 : ℝ) else 1)
      (κ' := fun m' => if G'.hit g' m' then (0 : ℝ) else 1)
      (cont := cont) (cont' := cont')
      hw ?_ ?_ hcont hw' hcm' hκ' hcont' x
    · intro m
      simp [hhit m]
    · intro m
      simp [hhit m]
  rw [KernelForm.gac, KernelForm.gac, hg x]
  by_cases hx : g x = true <;> simp [hx, hbelow]

end InterpMap

end SafeAgents

import Trial.Rules.EndlessHarmCompact
import Trial.Rules.EndlessHarmSelection
import Trial.Rules.EndlessRoomUnique
import Trial.Rules.EndlessMultiRoom
import Trial.Rules.VersionsManyGarden
import Trial.Rules.TeamRule
import Trial.Rules.HierTeam
/-!
# Selecting a whole-play behaviour when situations recur
Where a play may never end, the note's rule can have no consistent policy, one, or several.
This file separates the normative choice from the mathematical facts.
* `SelectsWhole Fits harm fallback b`: if some behaviour fits, `b` fits and has least
  `harm`; if no behaviour fits, `b` is the stated `fallback`.  The second branch is a
  normative choice, not a consequence of the rule.
* `exists_selectsWhole_of_compact` gives existence of a least-harm fitting behaviour on a
  nonempty compact fitting set with continuous harm; `selectsWhole_iff_of_exists`,
  `selectsWhole_iff_of_none`, `selectsWhole_unique_of_unique_fit` and
  `selectsWhole_unique_of_strictMin` give the exact behaviour of the sentence.
* For an `OpenHier` with finite human type and a finite transition-closed set `F` satisfying the fields of
  `WholeRule`, the fitting policies form a nonempty compact set. Every harm continuous on that
  set has a least-harm fitting behaviour; with a unique steady policy the selection is unique.
  No `SameTime` condition is used. The direct Team specialisations are
  `exists_picksLeastHarm_teamWholePlay` and `existsUnique_selectsWhole_teamOfPolicyUnique`.
* `EndlessRoomDifferent.RoomUnique.numericRoom` has different positive durations and a
  unique steady policy, so the selection theorem applies without `SameTime`.
* `Garden.ceiling_not_enough` gives a whole-play world in which no policy fits; there the
  least-harm branch is empty and the fallback branch is the stated choice.
-/
namespace SafeAgents.OpenHier.WholePlaySelection
open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.OpenHier
open SafeAgents.OpenHier.Garden
/-! ## The abstract selection sentence: fitting behaviour or stated fallback -/
variable {B : Type*}
/-- **The normative whole-play selection sentence.**  If at least one behaviour fits, the
selected behaviour fits and minimizes `harm`; if none fits, the selected behaviour is the
stated `fallback`.  The two clauses are separate: the fallback clause is a choice, not a
claim that anything fits. -/
def SelectsWhole (Fits : B → Prop) (harm : B → ℝ) (fallback : B) (b : B) : Prop :=
  ((∃ b', Fits b') ∧ SafeAgents.CompactSelection.PicksLeastHarm Fits harm b) ∨
    ((¬ ∃ b', Fits b') ∧ b = fallback)
/-- In the fitting branch the sentence says exactly that `b` fits and has least harm. -/
theorem selectsWhole_iff_of_exists {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (h : ∃ b', Fits b') :
    SelectsWhole Fits harm fallback b ↔
      Fits b ∧ ∀ c, Fits c → harm b ≤ harm c := by
  unfold SelectsWhole
  constructor
  · rintro (⟨-, hb⟩ | ⟨hno, -⟩)
    · exact hb
    · exact absurd h hno
  · intro hb
    exact Or.inl ⟨h, hb⟩
/-- In the no-fitting branch the sentence returns precisely the fallback. -/
theorem selectsWhole_iff_of_none {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (h : ¬ ∃ b', Fits b') :
    SelectsWhole Fits harm fallback b ↔ b = fallback := by
  unfold SelectsWhole
  constructor
  · rintro (⟨hne, -⟩ | ⟨-, hb⟩)
    · exact absurd hne h
    · exact hb
  · intro hb
    exact Or.inr ⟨h, hb⟩
/-- A least-harm fitting behaviour satisfies the selection sentence whenever anything fits. -/
theorem selectsWhole_of_picksLeastHarm {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (h : ∃ b', Fits b')
    (hb : SafeAgents.CompactSelection.PicksLeastHarm Fits harm b) :
    SelectsWhole Fits harm fallback b :=
  Or.inl ⟨h, hb⟩
/-- With no fitting behaviour, the fallback satisfies the selection sentence. -/
theorem selectsWhole_fallback {Fits : B → Prop} {harm : B → ℝ} {fallback : B}
    (h : ¬ ∃ b', Fits b') : SelectsWhole Fits harm fallback fallback :=
  Or.inr ⟨h, rfl⟩
/-- A selected behaviour fits whenever anything fits. -/
theorem selectsWhole_fits {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (hb : SelectsWhole Fits harm fallback b) (h : ∃ b', Fits b') : Fits b := by
  rw [selectsWhole_iff_of_exists h] at hb
  exact hb.1
/-- If nothing fits, a selected behaviour is the fallback and in particular does not fit. -/
theorem selectsWhole_eq_fallback {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (hb : SelectsWhole Fits harm fallback b) (h : ¬ ∃ b', Fits b') : b = fallback :=
  (selectsWhole_iff_of_none h).1 hb
/-- A selected fitting behaviour has least harm among all fitting behaviours. -/
theorem selectsWhole_least {Fits : B → Prop} {harm : B → ℝ} {fallback b c : B}
    (hb : SelectsWhole Fits harm fallback b) (hc : Fits c) : harm b ≤ harm c := by
  unfold SelectsWhole at hb
  rcases hb with ⟨hex, hb⟩ | ⟨hno, -⟩
  · exact hb.2 c hc
  · exact absurd ⟨c, hc⟩ hno
/-- Any two selected fitting behaviours have the same harm. -/
theorem selectsWhole_harm_unique {Fits : B → Prop} {harm : B → ℝ} {fallback b c : B}
    (hb : SelectsWhole Fits harm fallback b) (hc : SelectsWhole Fits harm fallback c)
    (hex : ∃ b', Fits b') : harm b = harm c := by
  rw [selectsWhole_iff_of_exists hex] at hb hc
  exact le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)
/-- If exactly one behaviour fits, the selection sentence returns it and is unique. -/
theorem selectsWhole_unique_of_unique_fit {Fits : B → Prop} {harm : B → ℝ} {fallback b : B}
    (h : ∃! b₀, Fits b₀) (hb : SelectsWhole Fits harm fallback b) : b = h.choose := by
  have hex : ∃ b', Fits b' := ⟨h.choose, h.choose_spec.1⟩
  have hfit : Fits b := selectsWhole_fits hb hex
  exact h.choose_spec.2 b hfit
/-- If a fitting behaviour is the unique strict minimizer of harm, then it is the unique
selection. -/
theorem selectsWhole_unique_of_strictMin {Fits : B → Prop} {harm : B → ℝ} {fallback b b₀ : B}
    (hfit : Fits b₀) (hstrict : ∀ c, Fits c → c ≠ b₀ → harm b₀ < harm c)
    (hb : SelectsWhole Fits harm fallback b) : b = b₀ := by
  have hex : ∃ b', Fits b' := ⟨b₀, hfit⟩
  have hb' := (selectsWhole_iff_of_exists hex).1 hb
  by_contra hne
  have hlt : harm b₀ < harm b := hstrict b hb'.1 hne
  have hle : harm b ≤ harm b₀ := hb'.2 b₀ hfit
  linarith
/-- On a nonempty compact fitting set with continuous harm, a least-harm fitting behaviour
exists, and hence a selection exists. -/
theorem exists_selectsWhole_of_compact [TopologicalSpace B] {Fits : B → Prop} {harm : B → ℝ}
    {fallback : B} (hcompact : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ b, SelectsWhole Fits harm fallback b := by
  obtain ⟨b, hb⟩ := SafeAgents.CompactSelection.exists_picksLeastHarm_of_isCompact
    hcompact hne hcont
  exact ⟨b, selectsWhole_of_picksLeastHarm hne hb⟩
/-- If no behaviour fits, the fallback gives a selection; no least-harm fitting pick exists. -/
theorem exists_selectsWhole_of_noFits {Fits : B → Prop} {harm : B → ℝ} {fallback : B}
    (h : ¬ ∃ b, Fits b) :
    (∃ b, SelectsWhole Fits harm fallback b) ∧
      ¬ ∃ b, SafeAgents.CompactSelection.PicksLeastHarm Fits harm b := by
  refine ⟨⟨fallback, selectsWhole_fallback h⟩, ?_⟩
  rintro ⟨b, hb, -⟩
  exact h ⟨b, hb⟩
/-- **Uniqueness of the selection under a unique fitting behaviour.**  If the fitting
behaviour is unique on a nonempty fitting set, then the selection exists and is unique,
whatever the harm. -/
theorem existsUnique_selectsWhole_of_unique_fit {Fits : B → Prop}
    {harm : B → ℝ} {fallback : B} (hunique : ∃! b, Fits b) :
    ∃! b, SelectsWhole Fits harm fallback b := by
  refine ⟨hunique.choose, ?_, fun c hc => selectsWhole_unique_of_unique_fit hunique hc⟩
  have hfit : Fits hunique.choose := hunique.choose_spec.1
  refine selectsWhole_of_picksLeastHarm ⟨hunique.choose, hfit⟩ ⟨hfit, fun c hc => ?_⟩
  rw [hunique.choose_spec.2 c hc]
/-- **Unique selection under a strict minimizer.** -/
theorem existsUnique_selectsWhole_of_strictMin {Fits : B → Prop}
    {harm : B → ℝ} {fallback : B} {b₀ : B} (hfit : Fits b₀)
    (hstrict : ∀ c, Fits c → c ≠ b₀ → harm b₀ < harm c) :
    ∃! b, SelectsWhole Fits harm fallback b := by
  have hmin : SafeAgents.CompactSelection.PicksLeastHarm Fits harm b₀ := by
    refine ⟨hfit, fun c hc => ?_⟩
    by_cases hcb : c = b₀
    · exact hcb ▸ le_rfl
    · exact (hstrict c hc hcb).le
  refine ⟨b₀, selectsWhole_of_picksLeastHarm ⟨b₀, hfit⟩ hmin, fun c hc => ?_⟩
  exact selectsWhole_unique_of_strictMin hfit hstrict hc
/-! ## Finite small cases -/
/-- A finite fitting family with at least one member has a least-harm fitting choice. -/
theorem exists_selectsWhole_finset (s : Finset B)
    (Fits : B → Prop) (harm : B → ℝ) (fallback : B) (h : ∃ b ∈ s, Fits b) :
    ∃ b, SelectsWhole (fun c => c ∈ s ∧ Fits c) harm fallback b := by
  obtain ⟨b, hbs, hbf, hmin⟩ :=
    SafeAgents.OpenHier.FittingSelection.exists_picksLeastFitting_finset s Fits harm h
  refine ⟨b, ?_⟩
  have hex : ∃ c, c ∈ s ∧ Fits c := ⟨b, hbs, hbf⟩
  rw [selectsWhole_iff_of_exists hex]
  exact ⟨⟨hbs, hbf⟩, fun c hc => hmin c hc.1 hc.2⟩
section SmallCases
/-- Harm on two actions: the first action has value zero and the second value one. -/
def smallHarm (b : Bool) : ℝ := if b then 0 else 1
/-- **A tie is not a unique selection.** Both Boolean behaviours fit and have the same harm,
so both satisfy the selection sentence. -/
theorem small_tie_not_unique :
    ∃ b c : Bool, b ≠ c ∧
      SelectsWhole (fun _ : Bool => True) (fun _ => 0) false b ∧
      SelectsWhole (fun _ : Bool => True) (fun _ => 0) false c := by
  refine ⟨true, false, by decide, ?_, ?_⟩ <;>
    apply selectsWhole_of_picksLeastHarm ⟨false, trivial⟩ <;>
    exact ⟨trivial, fun _ _ => le_rfl⟩
/-- **A strict minimum attains a unique selection.** The first Boolean action has strictly
least harm, so the selection sentence has exactly one witness. -/
theorem small_strict_unique :
    ∃! b : Bool, SelectsWhole (fun _ : Bool => True) smallHarm false b := by
  apply existsUnique_selectsWhole_of_strictMin (b₀ := true) trivial
  intro c _ hne
  cases c <;> simp [smallHarm] at *
end SmallCases
section TeamCorollary
variable {X Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]
omit [DecidableEq Rb] [DecidableEq A] in
/-- **Team corollary for a finite candidate family.** If a finite family of joint team
behaviours contains one that follows `R`, least-harm selection with the stated fallback exists.
This is the finite-candidate corollary, not an existence theorem for arbitrary endless teams. -/
theorem exists_selectsWhole_teamRule_finset
    (R : TeamRule X Rb A) (s : Finset (X → Rb → A → ℝ))
    (harm : (X → Rb → A → ℝ) → ℝ) (fallback : X → Rb → A → ℝ)
    (h : ∃ b ∈ s, R.Follows b) :
    ∃ b, SelectsWhole (fun c => c ∈ s ∧ R.Follows c) harm fallback b :=
  exists_selectsWhole_finset s (fun c => R.Follows c) harm fallback h
end TeamCorollary
/-! ## Whole-play fitting on a finite set of situations -/
section WholePlayRule
variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}
/-- The situations of the finite set `F`, as an index type for behaviours. -/
abbrev OnSet (F : Finset (Sit ι St)) := {s // s ∈ F}
/-- The menu at a situation of `F`, as the finite list that `behaviours` expects. -/
noncomputable def menuList (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (i : OnSet F) : List Ar :=
  by classical exact (N.base.menuAt i.1).toList
/-- The policies on the finite set `F` that give laws on the menus where the robot chooses. -/
noncomputable def behavioursOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) :
    Set (OnSet F → Ar → ℝ) :=
  Constrained.behaviours (fun i => N.Moves i.1) (menuList N F)
/-- A policy on the index set `F` lifted to all situations, with value zero outside `F`. -/
theorem lawsIn_everywhere {x : OnSet F → Ar → ℝ} (hx : x ∈ behavioursOn N F) :
    N.LawsIn F (everywhere F x) := by
  intro s hs hm
  have h1 := (hx ⟨s, hs⟩).1 hm
  have e : everywhere F x s = x ⟨s, hs⟩ := everywhere_of x hs
  change x ⟨s, hs⟩ ∈ lawsOn (N.base.menuAt s).toList at h1
  rw [e]
  exact h1
/-- The uniform-on-menu policy as the canonical fallback behaviour on `F`. -/
noncomputable def defaultBehaviour (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) :
    OnSet F → Ar → ℝ := by
  classical
  exact fun i => if N.Moves i.1 then
    fun a => (Constrained.boltz ((N.base.menuAt i.1).toList) (fun _ => 0)).toFinsupp a
  else fun _ => 0
/-- The fallback behaviour lies in the finite behaviour space whenever every menu is nonempty. -/
theorem defaultBehaviour_mem
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) :
    defaultBehaviour N F ∈ behavioursOn N F := by
  classical
  intro i
  constructor
  · intro hM
    change (if N.Moves i.1 then
      fun a => (Constrained.boltz ((N.base.menuAt i.1).toList) (fun _ => 0)).toFinsupp a
      else fun _ => 0) ∈ lawsOn (menuList N F i)
    rw [ite_eq_left hM]
    change (fun a => (Constrained.boltz ((N.base.menuAt i.1).toList) (fun _ => 0)).toFinsupp a) ∈
      lawsOn (N.base.menuAt i.1).toList
    exact Constrained.boltz_mem (hm i.1 i.2 hM).toList_ne_nil
      (Finset.nodup_toList _) _
  · intro hM
    change (if N.Moves i.1 then
      fun a => (Constrained.boltz ((N.base.menuAt i.1).toList) (fun _ => 0)).toFinsupp a
      else fun _ => 0) = 0
    exact ite_eq_right hM
/-- **The data of the finite recurrent rule on a set of situations.** The fields are
precisely the hypotheses that `steady_exists` needs; in particular there is no `SameTime`
condition, so moves of different durations are allowed. -/
structure WholeRule [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) where
  /-- hand-overs lower the rank -/
  hand : N.base.HandLaw
  /-- the signs of the data of the metric -/
  sound : N.Sound
  /-- a play does not leave `F` -/
  stays : N.StaysIn F
  /-- time goes on -/
  time : N.TimeRuns F
  /-- the robot has an action where it chooses -/
  menus : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty
  /-- weighted numbers of goals are finite for every lawful policy -/
  counts : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V
namespace WholeRule
variable [Fintype H] (R : WholeRule N F)
/-- The selected values of the weighted numbers of goals for a behaviour on `F`. -/
noncomputable def V (x : ↥(behavioursOn N F)) : H → Sit ι St → ℝ :=
  Classical.choose (R.counts (everywhere F x.1) (lawsIn_everywhere x.2))
/-- The chosen numbers solve the count recursion. -/
theorem V_counts (x : ↥(behavioursOn N F)) :
    N.CountsOn F (everywhere F x.1) (R.V x) :=
  Classical.choose_spec (R.counts (everywhere F x.1) (lawsIn_everywhere x.2))
/-- The selected values of `V_L` for a behaviour on `F`. -/
noncomputable def W (x : ↥(behavioursOn N F)) : Sit ι St → ℝ :=
  Classical.choose (lowsOn_exists R.hand R.sound R.stays R.time
    (lawsIn_everywhere x.2) (R.V x))
/-- The chosen values solve the long-term recursion. -/
theorem W_lows (x : ↥(behavioursOn N F)) :
    N.LowsOn F (everywhere F x.1) (R.V x) (R.W x) :=
  Classical.choose_spec (lowsOn_exists R.hand R.sound R.stays R.time
    (lawsIn_everywhere x.2) (R.V x))
/-- The rule map on behaviours: it applies the note's rule to the values `W x` where the
robot chooses, and is zero elsewhere. -/
noncomputable def ruleMap (x : ↥(behavioursOn N F)) : OnSet F → Ar → ℝ := by
  classical
  exact fun i a => if N.Moves i.1 then N.ruleOf (R.W x) i.1 a else 0
/-- The rule map sends behaviours to behaviours. -/
theorem ruleMap_mem (x : ↥(behavioursOn N F)) : R.ruleMap x ∈ behavioursOn N F := by
  classical
  intro i
  constructor
  · intro hM
    have hr : R.ruleMap x i = N.ruleOf (R.W x) i.1 := by
      funext a
      simp [ruleMap, hM]
    rw [hr]
    change N.ruleOf (R.W x) i.1 ∈ lawsOn (N.base.menuAt i.1).toList
    exact ruleOf_mem N (R.W x) (R.menus i.1 i.2 hM)
  · intro hM
    have hr : R.ruleMap x i = 0 := by
      funext a
      simp [ruleMap, hM]
    exact hr
omit [Fintype H] in
/-- The chosen count values depend continuously on the behaviour. -/
theorem continuous_everywhere {s : Sit ι St} (hs : s ∈ F) (a : Ar) :
    Continuous fun x : ↥(behavioursOn N F) => everywhere F x.1 s a := by
  have h : Continuous fun x : ↥(behavioursOn N F) => x.1 ⟨s, hs⟩ a :=
    (continuous_apply a).comp ((continuous_apply _).comp continuous_subtype_val)
  exact h.congr fun x => (congrFun (everywhere_of x.1 hs) a).symm
/-- The chosen count values depend continuously on the behaviour. -/
theorem continuous_V (h : H) {s : Sit ι St} (hs : s ∈ F) :
    Continuous fun x : ↥(behavioursOn N F) => R.V x h s := by
  exact counts_continuous R.hand R.sound R.stays
    (q := fun x : ↥(behavioursOn N F) => everywhere F x.1)
    (fun x => lawsIn_everywhere x.2)
    (fun s hs a => continuous_everywhere hs a)
    (fun x => R.V_counts x) h s hs
/-- The chosen `V_L` values depend continuously on the behaviour. -/
theorem continuous_W {s : Sit ι St} (hs : s ∈ F) :
    Continuous fun x : ↥(behavioursOn N F) => R.W x s := by
  exact lows_continuous R.hand R.sound R.stays R.time
    (q := fun x : ↥(behavioursOn N F) => everywhere F x.1)
    (fun x => lawsIn_everywhere x.2)
    (fun s hs a => continuous_everywhere hs a)
    (fun x => R.V_counts x) (fun x => R.W_lows x) s hs
/-- The rule map is continuous on the behaviour space. -/
theorem continuous_ruleMap : Continuous R.ruleMap := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  unfold ruleMap
  by_cases hM : N.Moves i.1
  · simp only [hM, ite_true]
    exact ruleOf_continuous R.sound R.stays
      (fun x s hs => (R.W_lows x).pos s hs)
      (fun s hs => R.continuous_W hs) i.2 hM a
  · simp only [hM, ite_false]
    exact continuous_const
/-- **A behaviour fits the finite recurrent rule** if it is steady with some weights and values on
`F`.  Under the hypotheses of `WholeRule`, the weights and values are unique on `F`, so
this predicate depends only on the behaviour. -/
def Fits (_R₀ : WholeRule N F) (x : ↥(behavioursOn N F)) : Prop :=
  ∃ V W, N.Steady F (everywhere F x.1) V W
/-- The fitting behaviours are precisely the fixed points of the rule map. -/
theorem fixed_iff_fits (x : ↥(behavioursOn N F)) :
    R.ruleMap x = x.1 ↔ R.Fits x := by
  classical
  constructor
  · intro hfix
    refine ⟨R.V x, R.W x, R.V_counts x, R.W_lows x, ?_⟩
    intro s hs hm a
    have h1 : everywhere F x.1 s a = x.1 ⟨s, hs⟩ a := by
      rw [everywhere_of x.1 hs]
    have h2 : R.ruleMap x ⟨s, hs⟩ a = x.1 ⟨s, hs⟩ a :=
      congrFun (congrFun hfix ⟨s, hs⟩) a
    unfold ruleMap at h2
    rw [ite_eq_left hm] at h2
    rw [h1]
    exact h2.symm
  · rintro ⟨V, W, hcounts, hlows, hrule⟩
    have hxlaw := lawsIn_everywhere x.2
    have hVlaw : N.LawsIn F (everywhere F x.1) := hxlaw
    have hVeq : ∀ g, ∀ s ∈ F, V g s = R.V x g s :=
      fun g s hs => CountsOn.unique R.hand R.sound R.stays hVlaw hcounts (R.V_counts x) g s hs
    have hWeq : ∀ s ∈ F, W s = R.W x s :=
      fun s hs => LowsOn.unique R.hand R.sound R.stays R.time hVlaw
        (hlows.of_counts hVeq) (R.W_lows x) s hs
    apply funext
    intro i
    apply funext
    intro a
    by_cases hM : N.Moves i.1
    · have hx1 : x.1 i a = everywhere F x.1 i.1 a :=
        (congrFun (everywhere_of x.1 i.2) a).symm
      have hrule' : everywhere F x.1 i.1 a = N.ruleOf W i.1 a := hrule i.1 i.2 hM a
      have hrule'' : N.ruleOf W i.1 a = N.ruleOf (R.W x) i.1 a :=
        ruleOf_congr R.stays hWeq i.2 hM a
      unfold ruleMap
      rw [ite_eq_left hM]
      exact (hx1.trans (hrule'.trans hrule'')).symm
    · have hxzero : x.1 i = 0 := (x.2 i).2 hM
      unfold ruleMap
      rw [ite_eq_right hM]
      exact (congrFun hxzero a).symm
/-- The fitting set is nonempty: a rule map of the compact behaviour space has a fixed point. -/
theorem exists_fits : ∃ x, R.Fits x := by
  classical
  have : Finite (OnSet F) := F.finite_toSet.to_subtype
  have hne : (behavioursOn N F).Nonempty := by
    apply Constrained.behaviours_nonempty
    intro i hM
    exact ⟨(R.menus i.1 i.2 hM).toList_ne_nil, Finset.nodup_toList _⟩
  obtain ⟨x, hx⟩ := Constrained.fixed_on_behaviours hne
    (F := fun x => R.ruleMap x) (fun x => R.ruleMap_mem x) R.continuous_ruleMap
  exact ⟨x, (R.fixed_iff_fits x).1 hx⟩
/-- The fitting set is compact in the finite behaviour space. -/
theorem isCompact_fits :
    IsCompact {x : ↥(behavioursOn N F) | R.Fits x} := by
  classical
  have : CompactSpace ↥(behavioursOn N F) :=
    isCompact_iff_compactSpace.1
      (Constrained.isCompact_behaviours (I := OnSet F) (A := Ar)
        (fun i => N.Moves i.1) (menuList N F))
  have hclosed : IsClosed {x : ↥(behavioursOn N F) | R.ruleMap x = x.1} :=
    isClosed_eq R.continuous_ruleMap continuous_subtype_val
  have hset : {x : ↥(behavioursOn N F) | R.Fits x} =
      {x : ↥(behavioursOn N F) | R.ruleMap x = x.1} := by
    ext x
    exact (R.fixed_iff_fits x).symm
  rw [hset]
  exact hclosed.isCompact
/-- **Finite recurrent least-harm selection for the note's rule.** For every harm continuous on
the fitting set there is a fitting behaviour of least harm. No `SameTime` assumption is used, so
moves whose durations differ are included. -/
theorem exists_picksLeastHarm_wholePlay
    (harm : ↥(behavioursOn N F) → ℝ)
    (hharm : ContinuousOn harm {x : ↥(behavioursOn N F) | R.Fits x}) :
    ∃ x, SafeAgents.CompactSelection.PicksLeastHarm R.Fits harm x :=
  SafeAgents.CompactSelection.exists_picksLeastHarm_of_isCompact R.isCompact_fits R.exists_fits hharm
/-- The value `V_L` at a fixed situation of `F` as a harm functional on behaviours. -/
noncomputable def lowHarm (s₀ : Sit ι St) (x : ↥(behavioursOn N F)) : ℝ :=
  R.W x s₀
/-- At a situation of `F` the low-value harm is continuous in the behaviour. -/
theorem continuous_lowHarm {s₀ : Sit ι St} (hs₀ : s₀ ∈ F) :
    Continuous (R.lowHarm s₀) :=
  R.continuous_W hs₀
/-- **Least low value at a reference situation.** Every finite recurrent rule has a fitting
behaviour whose `V_L` at a chosen situation of `F` is least among all fitting behaviours, with no
`SameTime` hypothesis. -/
theorem exists_picksLeastLow_wholePlay {s₀ : Sit ι St} (hs₀ : s₀ ∈ F) :
    ∃ x, R.Fits x ∧ ∀ y, R.Fits y → R.lowHarm s₀ x ≤ R.lowHarm s₀ y := by
  obtain ⟨x, hx⟩ := R.exists_picksLeastHarm_wholePlay (R.lowHarm s₀)
    (R.continuous_lowHarm hs₀).continuousOn
  exact ⟨x, hx⟩
/-- Any two steady policies agree where the robot chooses. -/
def PolicyUnique (_R₀ : WholeRule N F) : Prop :=
  ∀ p V W p' V' W', N.Steady F p V W → N.Steady F p' V' W' →
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a
/-- If steady policies agree on moves, fitting behaviours on `F` are unique. -/
theorem fits_unique_of_policyUnique (huniq : R.PolicyUnique)
    {x y : ↥(behavioursOn N F)} (hx : R.Fits x) (hy : R.Fits y) : x = y := by
  classical
  obtain ⟨V, W, hxS⟩ := hx
  obtain ⟨V', W', hyS⟩ := hy
  have hpol : everywhere F x.1 = everywhere F y.1 := by
    funext s a
    by_cases hs : s ∈ F
    · by_cases hm : N.Moves s
      · exact huniq _ _ _ _ _ _ hxS hyS s hs hm a
      · have hxz : x.1 ⟨s, hs⟩ = 0 := (x.2 ⟨s, hs⟩).2 hm
        have hyz : y.1 ⟨s, hs⟩ = 0 := (y.2 ⟨s, hs⟩).2 hm
        rw [everywhere_of x.1 hs, everywhere_of y.1 hs, hxz, hyz]
    · simp only [everywhere, dite_eq_right hs]
  apply Subtype.ext
  funext i a
  have e := congrFun (congrFun hpol i.1) a
  rwa [everywhere_of x.1 i.2, everywhere_of y.1 i.2] at e
/-- With a unique steady policy, the finite recurrent selection sentence has exactly one
selected behaviour, whatever the harm and the fallback. -/
theorem existsUnique_selectsWhole_of_policyUnique (huniq : R.PolicyUnique)
    (harm : ↥(behavioursOn N F) → ℝ) (fallback : ↥(behavioursOn N F)) :
    ∃! x, SelectsWhole R.Fits harm fallback x := by
  obtain ⟨x, hx⟩ := R.exists_fits
  have hunique : ∃! y, R.Fits y :=
    ⟨x, hx, fun y hy => R.fits_unique_of_policyUnique huniq hy hx⟩
  exact existsUnique_selectsWhole_of_unique_fit hunique
end WholeRule
end WholePlayRule
section TeamHierarchyCorollary
variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} [Fintype H]
/-- **Team corollary: finite recurrent least-harm selection for joint robot actions.**
Specialise the finite-set theorem to the hierarchy `T.hier` of a team. -/
theorem exists_picksLeastHarm_teamWholePlay
    (T : SafeAgents.Team H A Rb Act B Γ Θ ι St) {F : Finset (Sit ι St)}
    (R : WholeRule T.hier F) (harm : ↥(behavioursOn T.hier F) → ℝ)
    (hharm : ContinuousOn harm {x | R.Fits x}) :
    ∃ x, SafeAgents.CompactSelection.PicksLeastHarm R.Fits harm x :=
  R.exists_picksLeastHarm_wholePlay harm hharm
/-- **Team corollary: unique selection when joint steady policies are unique.** -/
theorem existsUnique_selectsWhole_teamOfPolicyUnique
    (T : SafeAgents.Team H A Rb Act B Γ Θ ι St) {F : Finset (Sit ι St)}
    (R : WholeRule T.hier F) (huniq : R.PolicyUnique)
    (harm : ↥(behavioursOn T.hier F) → ℝ) (fallback : ↥(behavioursOn T.hier F)) :
    ∃! x, SelectsWhole R.Fits harm fallback x :=
  R.existsUnique_selectsWhole_of_policyUnique huniq harm fallback
end TeamHierarchyCorollary
/-! ## The no-fitting-behaviour case on a whole play -/
section WholePlays
variable {H A Ar ι : Type} {St : ι → Type}
/-- **Whole-play fitting without a finite horizon.**  A policy fits the note's rule on all
of an endless play if it is lawful everywhere and every finite set `F` is steady with the
cut limits `countForever` and `lowForever`. -/
def WholePlayFits [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) : Prop :=
  N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p)
/-- The uniform-on-menu policy as fallback on all situations. -/
noncomputable def uniformPolicy (N : OpenHier H A Ar ι St) : Sit ι St → Ar → ℝ := by
  classical
  exact fun s => if N.Moves s then
    fun a => (Constrained.boltz ((N.base.menuAt s).toList) (fun _ => 0)).toFinsupp a
  else fun _ => 0
/-- The uniform-on-menu policy is lawful whenever every menu is nonempty. -/
theorem uniformPolicy_laws (N : OpenHier H A Ar ι St)
    (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    N.Laws (uniformPolicy N) := by
  classical
  intro s hM
  unfold uniformPolicy
  rw [ite_eq_left hM]
  exact Constrained.boltz_mem (hm s hM).toList_ne_nil (Finset.nodup_toList _) _
/-- **A whole-play world in which no policy fits.**  For `ζ ≥ 1` the garden of
`VersionsManyGarden` has no lawful policy that is steady on every finite set; hence the
least-harm fitting branch of `SelectsWhole` is empty. -/
theorem garden_noFitting (m : MetricPar) (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) :
    ∃ (w : OneHumanWorld Deed Bool Spot) (v l : Spot → ℝ),
      w.Ok ∧ (∀ x : Spot, 1 ≤ v x) ∧ (∀ x : Spot, 0 < l x) ∧
        (w.data m v l).base.HandLaw ∧ (w.data m v l).Sound ∧
        (∀ s, (w.data m v l).Moves s → ((w.data m v l).base.menuAt s).Nonempty) ∧
        ¬ ∃ p, WholePlayFits (w.data m v l) p := by
  obtain ⟨w, v, l, hok, hv, hl, _, _, hhand, hsound, hmenus, hno⟩ :=
    ceiling_not_enough m hζ hωH hξ hη hβ hp₀ hω
  exact ⟨w, v, l, hok, hv, hl, hhand, hsound, hmenus, hno⟩
/-- **The fallback branch in the no-fitting world.**  If no policy fits, the selection
sentence chooses the stated fallback and there is no least-harm fitting policy. -/
theorem garden_noFitting_selection (m : MetricPar) (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) :
    ∃ (w : OneHumanWorld Deed Bool Spot) (v l : Spot → ℝ),
      w.Ok ∧
        (¬ ∃ p, WholePlayFits (w.data m v l) p) ∧
        (∃ b, SelectsWhole (WholePlayFits (w.data m v l))
          (fun _ : Sit Unit (fun _ => Spot) → Bool → ℝ => 0)
          (uniformPolicy (w.data m v l)) b) ∧
        (¬ ∃ b, SafeAgents.CompactSelection.PicksLeastHarm
          (WholePlayFits (w.data m v l))
          (fun _ : Sit Unit (fun _ => Spot) → Bool → ℝ => 0) b) := by
  obtain ⟨w, v, l, hok, _, _, _, _, _, hno⟩ :=
    garden_noFitting m hζ hωH hξ hη hβ hp₀ hω
  have hsel := exists_selectsWhole_of_noFits
    (Fits := WholePlayFits (w.data m v l))
    (harm := fun _ : Sit Unit (fun _ => Spot) → Bool → ℝ => 0)
    (fallback := uniformPolicy (w.data m v l)) hno
  exact ⟨w, v, l, hok, hno, hsel.1, hsel.2⟩
end WholePlays
/-! ## Moves of different durations: the action-dependent-duration room -/
section DifferentDurations
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomUnique
/-- The whole-play rule data for the explicit room with durations `1` and `2` at the
critical boundary `β = η = 1`. -/
theorem numericWholeRule :
    WholeRule (N := numericRoom) (F := places) := by
  classical
  obtain ⟨-, -, hHand, hSound, hStays, hTime, -, -, hMenus, hCounts, -⟩ :=
    numericRoom_open_case
  exact { hand := hHand, sound := hSound, stays := hStays, time := hTime, menus := hMenus, counts := hCounts }
/-- In the action-dependent-duration room the steady policy is unique on moves, so
fitting behaviours are unique. -/
theorem numericWholeRule_policyUnique : numericWholeRule.PolicyUnique := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, p₀, V₀, W₀, -, -, huniq⟩ :=
    numericRoom_open_case
  intro p V W p' V' W' h h' s hs hm a
  calc p s a = p₀ s a := huniq p V W h s hs hm a
    _ = p' s a := (huniq p' V' W' h' s hs hm a).symm
/-- **Moves of different durations still give a unique finite recurrent selection.** The explicit
room has durations `1` and `2` (so `SameTime` fails), and its selection sentence has exactly one
selected behaviour for every harm and fallback. -/
theorem numericRoom_selectsWhole_unique
    (harm : ↥(behavioursOn numericRoom places) → ℝ)
    (fallback : ↥(behavioursOn numericRoom places)) :
    ¬ numericRoom.SameTime places ∧
      ∃! x, SelectsWhole numericWholeRule.Fits harm fallback x := by
  obtain ⟨-, -, -, -, -, -, -, hNotSame, -, -, -⟩ := numericRoom_open_case
  exact ⟨hNotSame, numericWholeRule.existsUnique_selectsWhole_of_policyUnique
    numericWholeRule_policyUnique harm fallback⟩
end DifferentDurations
end SafeAgents.OpenHier.WholePlaySelection

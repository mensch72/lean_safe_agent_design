import FixedPointTheorems.brouwer
import SafeAgents.Rules.ProposalExists

/-!
# Fixed points of rules on menus

Brouwer's theorem says that a continuous map of a convex, compact and nonempty set to itself leaves
some point fixed, in a space of finite dimension. The rules of this folder map the laws on a menu,
or the behaviours at several states, to laws or behaviours again. A menu is a finite list, but there
may be infinitely many actions in all; then the functions of the action form a space of infinite
dimension. Finitely many probabilities still say everything, so the theorem holds there too.

* `fixed_point_of_numbers`: Brouwer's theorem for a set whose elements finitely many linear and
  continuous numbers tell apart;
* **`fixed_law`**: for laws on one menu;
* **`fixed_behaviour`**: for behaviours at finitely many states;
* `behaviours`: the behaviours that have a law on the menu at every state where the robot chooses
  and the value 0 at the others; they form a convex (`convex_behaviours`) and compact
  (`isCompact_behaviours`) set. `fixed_on_behaviours`, `fixed_in_behaviours`: the theorem for them,
  and for a part of them.

Mathlib has no Brouwer theorem. This file is the only one that imports the package
`fixed-point-theorems`, which `lake-manifest.json` lists (it is inherited from GameTheory).
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-- The laws on a menu form a convex set.

* `A`: the actions
* `l`: the menu

The result is the convexity of `lawsOn l`. -/
theorem convex_lawsOn (l : List A) : Convex ℝ (lawsOn l) := by
  rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ x y hx hy hxy
  refine ⟨fun a => add_nonneg (mul_nonneg hx (p1 a)) (mul_nonneg hy (q1 a)), fun a ha => ?_, ?_⟩
  · show x * p a + y * q a = 0
    rw [p2 a ha, q2 a ha, mul_zero, mul_zero, add_zero]
  · show (l.map fun a => x * p a + y * q a).sum = 1
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
    show x * (l.map p).sum + y * (l.map q).sum = 1
    rw [p3, q3, mul_one, mul_one, hxy]

/-- **The behaviours on given menus**: a law on the menu at every state where the robot chooses, and
the value 0 at the other states.

* `I`, `A`: the states and the actions (implicit)
* `c`: the states where the robot chooses
* `l`: the menus

The result is a set of functions of the state and the action. -/
def behaviours (c : I → Prop) (l : I → List A) : Set (I → A → ℝ) :=
  {p | ∀ i, (c i → p i ∈ lawsOn (l i)) ∧ (¬ c i → p i = 0)}

/-- The behaviours form a product of sets, one for each state.

* `I`, `A`: the states and the actions (implicit)
* `c`, `[DecidablePred c]`, `l`: as in `behaviours`; it is decided where the robot chooses

The result is that equation. -/
theorem behaviours_eq (c : I → Prop) [DecidablePred c] (l : I → List A) : behaviours c l =
    Set.pi Set.univ fun i => if c i then lawsOn (l i) else {0} := by
  ext p
  simp only [behaviours, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  by_cases h : c i <;> simp [h]

/-- The behaviours form a convex set.

* `I`, `A`: the states and the actions (implicit)
* `c`, `l`: as in `behaviours`

The result is the convexity. -/
theorem convex_behaviours (c : I → Prop) (l : I → List A) : Convex ℝ (behaviours c l) := by
  classical
  rw [behaviours_eq]
  refine convex_pi fun i _ => ?_
  split_ifs
  exacts [convex_lawsOn _, convex_singleton _]

/-- The behaviours form a compact set.

* `I`, `A`: the states and the actions (implicit)
* `c`, `l`: as in `behaviours`

The result is the compactness, in the product topology. -/
theorem isCompact_behaviours (c : I → Prop) (l : I → List A) : IsCompact (behaviours c l) := by
  classical
  rw [behaviours_eq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  exacts [isCompact_lawsOn _, isCompact_singleton]

/-- **Brouwer's theorem for a set that finitely many numbers describe.** The set is convex and
compact, in a space that may have infinitely many dimensions, and finitely many linear and
continuous numbers tell its elements apart.

* `E`, `[AddCommGroup E]`, `[Module ℝ E]`, `[TopologicalSpace E]`: the space, with its sums,
  multiples and topology (`E` implicit)
* `J`, `[Fintype J]`: the names of the numbers, finitely many (`J` implicit)
* `S`, `hconv`, `hcomp`, `hne`: the set, convex, compact and not empty (`S` implicit)
* `π`, `hπ`, `hinj`: the numbers of each element; they are continuous and tell the elements of the
  set apart (`π` implicit)
* `T`: a continuous map of the set to itself

The result is an element that the map leaves fixed. -/
theorem fixed_point_of_numbers {E J : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype J] {S : Set E} (hconv : Convex ℝ S) (hcomp : IsCompact S) (hne : S.Nonempty)
    {π : E →ₗ[ℝ] (J → ℝ)} (hπ : Continuous π) (hinj : Set.InjOn π S) (T : C(↥S, ↥S)) :
    ∃ x, T x = x := by
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hcomp
  let e₀ : ↥S ≃ ↥(π '' S) := Equiv.Set.imageOfInjOn π S hinj
  have h₀ : Continuous e₀ := (hπ.comp continuous_subtype_val).subtype_mk _
  let e : ↥S ≃ₜ ↥(π '' S) := h₀.homeoOfEquivCompactToT2
  obtain ⟨y, hy⟩ := brouwer_fixed_point (π '' S) (hconv.linear_image π) (hcomp.image hπ)
    (hne.image π) ⟨fun y => e (T (e.symm y)), e.continuous.comp (T.continuous.comp
      e.symm.continuous)⟩
  exact ⟨e.symm y, e.injective (hy.trans (e.apply_symm_apply y).symm)⟩

/-- **Brouwer's theorem for laws on a menu.** There may be infinitely many actions; the menu is a
finite list.

* `A`: the actions (implicit)
* `S`, `hconv`, `hcomp`, `hne`: a convex, compact and nonempty set of functions of the action (`S`
  implicit)
* `l`, `hl`: the menu; the functions are 0 outside (`l` implicit)
* `T`: a continuous map of the set to itself

The result is an element that the map leaves fixed. -/
theorem fixed_law {S : Set (A → ℝ)} (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hne : S.Nonempty) {l : List A} (hl : ∀ p ∈ S, ∀ a, a ∉ l → p a = 0) (T : C(↥S, ↥S)) :
    ∃ x, T x = x := by
  have : Finite {a // a ∈ l} := (List.finite_toSet l).to_subtype
  cases nonempty_fintype {a // a ∈ l}
  refine fixed_point_of_numbers hconv hcomp hne (π := LinearMap.pi fun a : {a // a ∈ l} =>
    LinearMap.proj a.1) (continuous_pi fun a => continuous_apply a.1) (fun p hp q hq h => ?_) T
  funext a
  by_cases ha : a ∈ l
  · exact congrFun h ⟨a, ha⟩
  · rw [hl p hp a ha, hl q hq a ha]

/-- **Brouwer's theorem for behaviours at finitely many states.** There may be infinitely many
actions; the menu at each state is a finite list.

* `I`, `A`, `[Finite I]`: the states, finitely many, and the actions (`I`, `A` implicit)
* `S`, `hconv`, `hcomp`, `hne`: a convex, compact and nonempty set of behaviours (`S` implicit)
* `l`, `hl`: the menus; the behaviours are 0 outside (`l` implicit)
* `T`: a continuous map of the set to itself

The result is a behaviour that the map leaves fixed. -/
theorem fixed_behaviour [Finite I] {S : Set (I → A → ℝ)} (hconv : Convex ℝ S)
    (hcomp : IsCompact S) (hne : S.Nonempty) {l : I → List A}
    (hl : ∀ p ∈ S, ∀ i, ∀ a, a ∉ l i → p i a = 0) (T : C(↥S, ↥S)) : ∃ x, T x = x := by
  have : ∀ i, Finite {a // a ∈ l i} := fun i => (List.finite_toSet (l i)).to_subtype
  cases nonempty_fintype (Σ i, {a // a ∈ l i})
  let π : (I → A → ℝ) →ₗ[ℝ] ((Σ i, {a // a ∈ l i}) → ℝ) :=
    { toFun := fun p j => p j.1 j.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ : Continuous π := continuous_pi fun j =>
    (continuous_apply j.2.1).comp (continuous_apply j.1)
  refine fixed_point_of_numbers hconv hcomp hne hπ (fun p hp q hq h => ?_) T
  funext i a
  by_cases ha : a ∈ l i
  · exact congrFun h ⟨i, a, ha⟩
  · rw [hl p hp i a ha, hl q hq i a ha]

/-- If there is an action wherever the robot chooses, there is a behaviour.

* `I`, `A`: the states and the actions (implicit)
* `c`, `l`: as in `behaviours` (implicit)
* `h`: where the robot chooses, the menu is not empty and lists no action twice

The result is that the set is not empty. -/
theorem behaviours_nonempty {c : I → Prop} {l : I → List A}
    (h : ∀ i, c i → l i ≠ [] ∧ (l i).Nodup) : (behaviours c l).Nonempty := by
  classical
  refine ⟨fun i => if c i then (boltz (l i) fun _ => 0).toFinsupp else 0, fun i => ⟨fun hi => ?_,
    fun hi => ite_eq_right hi⟩⟩
  show (if c i then ((boltz (l i) fun _ => 0).toFinsupp : A → ℝ) else 0) ∈ lawsOn (l i)
  rw [ite_eq_left hi]
  exact boltz_mem (h i hi).1 (h i hi).2 _

/-- **A continuous map of behaviours on given menus has a fixed point.** There may be infinitely
many actions.

* `I`, `A`, `[Finite I]`: the states, finitely many, and the actions (`I`, `A` implicit)
* `c`, `l`, `hne`: the states where the robot chooses, and the menus (implicit); there is a
  behaviour
* `F`, `hF`, `hcont`: a continuous map that sends every behaviour to a behaviour (`F` implicit)

The result is a behaviour that the map leaves fixed. -/
theorem fixed_on_behaviours [Finite I] {c : I → Prop} {l : I → List A}
    (hne : (behaviours c l).Nonempty) {F : ↥(behaviours c l) → I → A → ℝ}
    (hF : ∀ p, F p ∈ behaviours c l) (hcont : Continuous F) : ∃ p, F p = p.1 := by
  obtain ⟨p, hp⟩ := fixed_behaviour (convex_behaviours c l) (isCompact_behaviours c l) hne (l := l)
    (fun p hp i a ha => by
      by_cases h : c i
      · exact ((hp i).1 h).2.1 a ha
      · rw [(hp i).2 h]
        rfl) ⟨fun p => ⟨F p, hF p⟩, hcont.subtype_mk _⟩
  exact ⟨p, congrArg Subtype.val hp⟩

/-- **A continuous map of a part of the behaviours on given menus has a fixed point.** There may be
infinitely many actions.

* `I`, `A`, `[Finite I]`: the states, finitely many, and the actions (`I`, `A` implicit)
* `c`, `l`: the states where the robot chooses, and the menus (implicit)
* `C`, `hC`, `hC'`: a convex and closed set of functions of the state and the action (`C` implicit)
* `F`, `hF`: a map that sends every behaviour in the set to a behaviour in the set
* `hcont`: it is continuous on these behaviours
* `p₀`, `h₀`: a behaviour in the set (`p₀` implicit)

The result is a behaviour in the set that the map leaves fixed. -/
theorem fixed_in_behaviours [Finite I] {c : I → Prop} {l : I → List A} {C : Set (I → A → ℝ)}
    (hC : Convex ℝ C) (hC' : IsClosed C) {F : ↥(behaviours c l ∩ C) → I → A → ℝ}
    (hF : ∀ p, F p ∈ behaviours c l ∩ C) (hcont : Continuous F) {p₀ : I → A → ℝ}
    (h₀ : p₀ ∈ behaviours c l ∩ C) : ∃ p, F p = p.1 := by
  obtain ⟨p, hp⟩ := fixed_behaviour ((convex_behaviours c l).inter hC)
    ((isCompact_behaviours c l).inter_right hC') ⟨p₀, h₀⟩ (l := l) (fun p hp i a ha => by
      by_cases h : c i
      · exact ((hp.1 i).1 h).2.1 a ha
      · rw [(hp.1 i).2 h]
        rfl) ⟨fun p => ⟨F p, hF p⟩, hcont.subtype_mk _⟩
  exact ⟨p, congrArg Subtype.val hp⟩

end SafeAgents.Constrained

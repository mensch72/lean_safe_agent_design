import SafeAgents.Rules.ProposalBrouwer

/-!
# A continuous rule on infinitely many menus has a behaviour that fits

A robot chooses in infinitely many situations, from a finite menu in each. A rule gives a law on
each menu, and it may read the whole behaviour. Which behaviours does the rule give back?

* **`fits_on_all`**: there is one, if what the rule gives depends continuously on the behaviour. For
  finitely many situations, with the rest fixed, this is Brouwer's theorem (`fixed_behaviour`). The
  behaviours that fit in a finite set of situations form a closed set, which shrinks as the set
  grows; since the behaviours form a compact space, some behaviour lies in all of them.
* **`fits_limit`**: every limit of behaviours that fit in more and more situations fits in all.

Continuity is meant for the product topology: two behaviours are close if they are close in finitely
many situations. `Trial/Rules/VersionsManyRecur.lean` applies this to the note's rule.

Definitions: `Constrained.allLaws`.
-/

namespace SafeAgents

open Filter Topology

namespace Constrained

variable {S A : Type}

/-- **All behaviours**: in each situation a law on the menu.

* `S`, `A`: the situations, maybe infinitely many, and the actions (implicit)
* `menu`: the menu of each situation

The result is a set of functions. -/
noncomputable def allLaws (menu : S → Finset A) : Set (S → A → ℝ) :=
  Set.pi Set.univ fun s => lawsOn (menu s).toList

/-- On every menu that is not empty there is a law.

* `A`: the actions (implicit)
* `t`, `h`: the menu, and that it is not empty (the first implicit)

The result is a proposition. -/
theorem lawsOn_nonempty {t : Finset A} (h : t.Nonempty) : (lawsOn t.toList).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := h
  refine ⟨fun b => if b = a then 1 else 0, fun b => ?_, fun b hb => ite_eq_right ?_, ?_⟩
  · show (0 : ℝ) ≤ if b = a then 1 else 0
    split_ifs <;> norm_num
  · rintro rfl
    exact hb (Finset.mem_toList.2 ha)
  · rw [Finset.sum_map_toList, Finset.sum_ite_eq' t a, ite_eq_left ha]

/-- **A continuous rule on infinitely many menus has a behaviour that fits.**

* `S`, `A`: the situations, maybe infinitely many, and the actions (implicit)
* `menu`, `hm`: the menus, and that they are not empty (the first implicit)
* `rule`, `h1`: for each behaviour what the rule gives for it, a law on each menu (the first
  implicit)
* `h2`: this law depends continuously on the behaviour, in the product topology

The result is a behaviour that the rule gives back, in all situations. -/
theorem fits_on_all {menu : S → Finset A} (hm : ∀ s, (menu s).Nonempty)
    {rule : ↥(allLaws menu) → S → A → ℝ} (h1 : ∀ p s, rule p s ∈ lawsOn (menu s).toList)
    (h2 : ∀ s a, Continuous fun p => rule p s a) : ∃ p : ↥(allLaws menu), rule p = p.1 := by
  classical
  have : CompactSpace ↥(allLaws menu) :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun s => isCompact_lawsOn _)
  choose p₀ hp₀ using fun s => lawsOn_nonempty (hm s)
  -- in finitely many situations some behaviour fits, with the rest fixed
  have fin : ∀ F : Finset S, ∃ p : ↥(allLaws menu), ∀ s ∈ F, rule p s = p.1 s := by
    intro F
    let K : Set ({s // s ∈ F} → A → ℝ) :=
      Set.pi Set.univ fun i : {s // s ∈ F} => lawsOn (menu i.1).toList
    let ext : ↥K → ↥(allLaws menu) := fun x =>
      ⟨fun s => if h : s ∈ F then x.1 ⟨s, h⟩ else p₀ s, fun s _ => by
        by_cases h : s ∈ F
        · simpa only [h, dite_true] using x.2 ⟨s, h⟩ (Set.mem_univ _)
        · simpa only [h, dite_false] using hp₀ s⟩
    have hext : Continuous ext := Continuous.subtype_mk (continuous_pi fun s => by
      by_cases h : s ∈ F
      · simp only [h, dite_true]
        exact (continuous_apply _).comp continuous_subtype_val
      · simp only [h, dite_false]
        exact continuous_const) _
    obtain ⟨x, hx⟩ := fixed_behaviour (convex_pi fun i _ => convex_lawsOn _)
      (isCompact_univ_pi fun i => isCompact_lawsOn _)
      ⟨fun i : {s // s ∈ F} => p₀ i.1, fun i _ => hp₀ i.1⟩ (l := fun i => (menu i.1).toList)
      (fun p hp i a ha => (hp i (Set.mem_univ _)).2.1 a ha)
      ⟨fun x => ⟨fun i : {s // s ∈ F} => rule (ext x) i.1, fun i _ => h1 _ _⟩, Continuous.subtype_mk
        (continuous_pi fun i : {s // s ∈ F} => continuous_pi fun a => (h2 i.1 a).comp hext) _⟩
    refine ⟨ext x, fun s hs => ?_⟩
    have e : rule (ext x) s = x.1 ⟨s, hs⟩ := congrFun (congrArg Subtype.val hx) ⟨s, hs⟩
    have e' : (ext x).1 s = x.1 ⟨s, hs⟩ := dite_eq_left hs
    exact e.trans e'.symm
  -- the behaviours that fit in one situation form a closed set
  obtain ⟨p, hp⟩ := CompactSpace.iInter_nonempty
    (t := fun s => {p : ↥(allLaws menu) | rule p s = p.1 s})
    (fun s => isClosed_eq (continuous_pi (h2 s))
      ((continuous_apply s).comp continuous_subtype_val))
    fun F => (fin F).imp fun p hp => Set.mem_iInter₂.2 hp
  exact ⟨p, funext fun s => Set.mem_iInter.1 hp s⟩

/-- **A limit of behaviours that fit in more and more situations fits in all of them.** For
example: behaviours that fit in one after the other of growing finite parts, whatever they are
outside.

* `S`, `A`: the situations, maybe infinitely many, and the actions (implicit)
* `menu`, `rule`: the menus, and for each behaviour what the rule gives for it (implicit)
* `h2`: this depends continuously on the behaviour, in the product topology
* `I`, `l`, `[l.NeBot]`: the names of the behaviours and the way they are run through (implicit)
* `p`, `p'`, `hp`: the behaviours and their limit (the first two implicit)
* `h`: in each situation the behaviours fit from some point on

The result: the rule gives the limit back. -/
theorem fits_limit {menu : S → Finset A} {rule : ↥(allLaws menu) → S → A → ℝ}
    (h2 : ∀ s a, Continuous fun p => rule p s a) {I : Type} {l : Filter I} [l.NeBot]
    {p : I → ↥(allLaws menu)} {p' : ↥(allLaws menu)} (hp : Tendsto p l (𝓝 p'))
    (h : ∀ s, ∀ᶠ i in l, rule (p i) s = (p i).1 s) : rule p' = p'.1 :=
  funext fun s => (isClosed_eq (continuous_pi (h2 s))
    ((continuous_apply s).comp continuous_subtype_val)).mem_of_tendsto hp (h s)

end Constrained

end SafeAgents

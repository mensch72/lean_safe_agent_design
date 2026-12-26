import Trial.Levels.EntityRelayRisk

/-!
# Trial: A player for a group: responsibility measured by the raise of the guaranteed likelihood

Plan task 6.6, second round. Variant 1 of the measures of responsibility adds up, over the acts of
the group on a play, how much each act raises the likelihood of the undesired outcomes that is
guaranteed whatever happens. `carried c g T` is the tree of the members if `T` is that of the
player (`EntityRelay.lean`).

* **`degree_carried_lbods`**: the degree of the player is the group degree of its members, for any
  number of moves in place of one, if every plan of the player is what some plans of its members
  amount to. In the first round this was a theorem for one move in place of two that follow each
  other in full knowledge of what has happened (`degree_oneMove`).
* The reason is `gammaT_carried`: the guaranteed likelihood is the same in both trees; and along the
  moves that carry out an act the rises add up to the rise of the act.

Without the condition on the plans neither degree is always the greater one (`startCoin_lbods`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step like pmin rmin gammaT)

namespace Entity

/-! ### The likelihood for one pair of plans -/

section Plans

variable {S S' : Responsibility.Sig} {O O' K I I' : Type} [DecidableEq I] [DecidableEq I']
  [Field K] {c : ∀ y, Relay S (S'.Act y)} {ag : Responsibility.OwnerMap S I}
  {G : Responsibility.Group I} {ag' : Responsibility.OwnerMap S' I'} {C : Responsibility.Group I'}

omit [DecidableEq I'] in
/-- a resolution of the tree in which the members move, read after the act that their plans amount
to.

* `[DecidableEq I]`, `[Field K]`, `[DecidablePred ε]`: equality in `I` can be decided; `K` is a
  field; it can be decided whether `ε` holds
* `S`, `O`, `K`, `I`, `ag`, `G`: the labels, the outcomes, the scalars, the players, the owners and
  the group (implicit)
* `ε`: the undesired outcomes, a decidable set
* `σ`, `τ`: the plans of the group and of the others
* `A`: the acts of the player (implicit)
* `u`: what follows each act of the player
* `m`: how the acts are carried out

The result is the pair of cases: all these moves are the group's, or none is. -/
theorem exists_res_tree (ε : Responsibility.Event O) [DecidablePred ε]
    (σ τ : Responsibility.Profile S) {A : Type} (u : A → GTree S O K) (m : Relay S A) :
    ((∀ y, m.Has y → ag y ∈ G) → ∀ r : Res (m.tree u), ∃ ρ : Res (u (m.act σ)),
        like ag G ε σ τ (m.tree u) r = like ag G ε σ τ (u (m.act σ)) ρ) ∧
      ((∀ y, m.Has y → ag y ∉ G) → ∀ r : Res (m.tree u), ∃ ρ : Res (u (m.act τ)),
        like ag G ε σ τ (m.tree u) r = like ag G ε σ τ (u (m.act τ)) ρ) := by
  induction m with
  | done b => exact ⟨fun _ r => ⟨r, rfl⟩, fun _ r => ⟨r, rfl⟩⟩
  | move z next ih =>
    refine ⟨fun h r => ?_, fun h r => ?_⟩
    · obtain ⟨ρ, hρ⟩ := (ih (σ z)).1 (fun y hy => h y (Or.inr ⟨_, hy⟩)) (r (σ z))
      refine ⟨ρ, Eq.trans ?_ hρ⟩
      simp only [Relay.tree, like]
      rw [ite_eq_left (h z (Or.inl rfl))]
    · obtain ⟨ρ, hρ⟩ := (ih (τ z)).2 (fun y hy => h y (Or.inr ⟨_, hy⟩)) (r (τ z))
      refine ⟨ρ, Eq.trans ?_ hρ⟩
      simp only [Relay.tree, like]
      rw [ite_eq_right (h z (Or.inl rfl))]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- every scenario of the members is one of the player, for given plans.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `ag`: who decides at each node (implicit)
* `G`, `C`: a group of players (implicit)
* `ag'`: who decides at each node of the second tree (implicit)
* `t`: the second tree
* `r`: an element of `Responsibility.Res (Entity.carried c g t)`
* `h`: `Entity.OwnersFit c ag G ag' C`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`: the two models (implicit)
* `c`: how the acts are carried out, `ag`, `G`, `ag'`, `C`: the owners and the groups (implicit),
  `h`: they fit
* `g`, `ε`: the outcomes of the finer model and the undesired ones, a decidable set
* `σ`, `τ`: the plans of the group's members and of the others
* the unnamed arguments: a tree of the coarser model and a resolution of the tree of the members

The result is a resolution of the tree of the player with the same likelihood. -/
theorem exists_res_carried (h : OwnersFit c ag G ag' C) (g : O' → O)
    (ε : Responsibility.Event O) [DecidablePred ε] (σ τ : Responsibility.Profile S) :
    ∀ (t : GTree S' O' K) (r : Res (carried c g t)), ∃ r' : Res t,
      like ag G ε σ τ (carried c g t) r =
        like ag' C (fun o => ε (g o)) (planOf c σ) (planOf c τ) t r'
  | .outcome _, _ => ⟨(), rfl⟩
  | .decision y t, r => by
      by_cases hy : ag' y ∈ C
      · obtain ⟨ρ, hρ⟩ := (exists_res_tree ε σ τ (fun b => carried c g (t b)) (c y)).1
          (fun z hz => (h y z hz).2 hy) r
        obtain ⟨r', hr⟩ := exists_res_carried h g ε σ τ (t _) ρ
        refine ⟨Res.extendDec ((c y).act σ) r', hρ.trans (hr.trans ?_)⟩
        simp only [like]
        rw [ite_eq_left hy]
        exact (congrArg (like ag' C _ _ _ _) (Res.extendDec_self ((c y).act σ) r')).symm
      · obtain ⟨ρ, hρ⟩ := (exists_res_tree ε σ τ (fun b => carried c g (t b)) (c y)).2
          (fun z hz hG => hy ((h y z hz).1 hG)) r
        obtain ⟨r', hr⟩ := exists_res_carried h g ε σ τ (t _) ρ
        refine ⟨Res.extendDec ((c y).act τ) r', hρ.trans (hr.trans ?_)⟩
        simp only [like]
        rw [ite_eq_right hy]
        exact (congrArg (like ag' C _ _ _ _) (Res.extendDec_self ((c y).act τ) r')).symm
  | .ambiguity _ t, (i, r) => by
      obtain ⟨r', hr⟩ := exists_res_carried h g ε σ τ (t i) (r i)
      exact ⟨Res.extendAmb i r', hr.trans (Responsibility.like_extendAmb _ _ _ i r').symm⟩
  | .chance ι p t, r => by
      choose r' hr using fun i => exists_res_carried h g ε σ τ (t i) (r i)
      refine ⟨r', ?_⟩
      show (ι.elems.map fun i => p i * _).sum = (ι.elems.map fun i => p i * _).sum
      exact congrArg List.sum (List.map_congr_left fun i _ => congrArg (p i * ·) (hr i))

/-- **The guaranteed likelihood is the same for the player and for its members**, if every plan of
the player is what some plans of its members amount to.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `hc`: `Entity.Covers c t`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`: as in
  `exists_res_carried`
* `t`: a tree of the coarser model (implicit), `hc`: the members cover its plans

The result is the equation. -/
theorem gammaT_carried (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] {t : GTree S' O' K} (hc : Covers c t) :
    gammaT ag G ε (carried c g t) = gammaT ag' C (fun o => ε (g o)) t := by
  apply le_antisymm
  · refine Responsibility.le_pmin fun σ' => Responsibility.le_pmin fun τ' =>
      Responsibility.le_rmin fun r' => ?_
    obtain ⟨σ, hσ⟩ := hc σ'
    obtain ⟨τ, hτ⟩ := hc τ'
    exact (Responsibility.pmin_le _ σ).trans ((Responsibility.pmin_le _ τ).trans
      ((Responsibility.rmin_le _ (carriedRes c g t r')).trans_eq
        ((like_carried h g ε σ τ t r').trans
          (Responsibility.like_congr_labels ag' C _ t (fun y hy => ⟨hσ y hy, hτ y hy⟩) r'))))
  · refine Responsibility.le_pmin fun σ => Responsibility.le_pmin fun τ =>
      Responsibility.le_rmin fun r => ?_
    obtain ⟨r', hr⟩ := exists_res_carried h g ε σ τ t r
    exact (Responsibility.pmin_le _ (planOf c σ)).trans
      ((Responsibility.pmin_le _ (planOf c τ)).trans
        ((Responsibility.rmin_le _ r').trans_eq hr.symm))

/-! ### Along a play -/

omit [IsStrictOrderedRing K] in
/-- the first step of a play in variant 1.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `s`: a step in the tree
* `p`: a path from the target of the step
* `S`, `O`, `K`, `I`, `ag`, `G`: the labels, the outcomes, the scalars, the players, the owners and
  the group (implicit)
* `ε`: the undesired outcomes, a decidable set
* `t`: the tree (implicit), `s`, `p`: a step and the way on

The result is the equation. -/
theorem lbods_cons (ε : Responsibility.Event O) [DecidablePred ε] {t : GTree S O K} (s : Step t)
    (p : Path s.target) : Responsibility.Rb_lbods ag G ε t (.cons s p) =
      (if t.isGdec ag G then gammaT ag G ε s.target - gammaT ag G ε t else 0) +
        Responsibility.Rb_lbods ag G ε s.target p := by
  simp only [Responsibility.Rb_lbods, Responsibility.pathSum, Path.prefixes, List.map_cons,
    List.map_map, List.sum_cons]
  rfl

omit [IsStrictOrderedRing K] in
/-- along the moves that carry out an act the rises add up.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `w`: a way through the move
* `S`, `O`, `K`, `I`, `ag`, `G`, `ε`: as in `lbods_cons`
* `A`: the acts of the player (implicit)
* `u`: what follows each act of the player
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `q`: the position after the act

The result is the pair of cases: all these moves are the group's, or none is. -/
theorem lbods_path (ε : Responsibility.Event O) [DecidablePred ε] {A : Type}
    (u : A → GTree S O K) {m : Relay S A} {b : A} (w : Relay.Way m b) (q : Path (u b)) :
    ((∀ y, m.Has y → ag y ∈ G) → Responsibility.Rb_lbods ag G ε (m.tree u) (w.path u q) =
        gammaT ag G ε (u b) - gammaT ag G ε (m.tree u) + Responsibility.Rb_lbods ag G ε (u b) q) ∧
      ((∀ y, m.Has y → ag y ∉ G) → Responsibility.Rb_lbods ag G ε (m.tree u) (w.path u q) =
        Responsibility.Rb_lbods ag G ε (u b) q) := by
  induction w with
  | done b =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    show Responsibility.Rb_lbods ag G ε (u b) q =
      gammaT ag G ε (u b) - gammaT ag G ε (u b) + Responsibility.Rb_lbods ag G ε (u b) q
    rw [sub_self, zero_add]
  | @move z next b a w ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := (ih q).1 fun y hy => h y (Or.inr ⟨a, hy⟩)
      have hz : ((Relay.move z next).tree u).isGdec ag G = true := decide_eq_true (h z (Or.inl rfl))
      refine (lbods_cons ε (t := (Relay.move z next).tree u) (.dec a) (w.path u q)).trans ?_
      rw [ite_eq_left hz]
      refine (congrArg (fun k => gammaT ag G ε ((next a).tree u) -
        gammaT ag G ε ((Relay.move z next).tree u) + k) e).trans ?_
      ring
    · have e := (ih q).2 fun y hy => h y (Or.inr ⟨a, hy⟩)
      have hz : ¬ ((Relay.move z next).tree u).isGdec ag G = true := fun k =>
        h z (Or.inl rfl) (of_decide_eq_true k)
      refine (lbods_cons ε (t := (Relay.move z next).tree u) (.dec a) (w.path u q)).trans ?_
      rw [ite_eq_right hz]
      exact (zero_add _).trans e

/-- **Variant 1: the degree of the player is the group degree of its members**, for every tree and
any number of moves in place of one, if every plan of the player is what some plans of its members
amount to.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `T`: the second tree (implicit)
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`: as in
  `gammaT_carried`
* `ways`: a way to carry out every act
* the unnamed arguments: the tree of the player (implicit), that the members cover its plans, and a
  play or another position

The result is the equation of the backward degrees. -/
theorem degree_carried_lbods (h : OwnersFit c ag G ag' C) (g : O' → O)
    (ε : Responsibility.Event O) [DecidablePred ε] (ways : ∀ y b, (c y).Way b) :
    ∀ {T : GTree S' O' K} (_ : Covers c T) (q : Path T),
      (Responsibility.lbods K).Rb S' ag' T (fun o => ε (g o)) C q =
        (Responsibility.lbods K).Rb S ag (carried c g T) ε G (play c g ways q)
  | .outcome _, _, .here => rfl
  | .decision _ _, _, .here => rfl
  | .ambiguity _ _, _, .here => rfl
  | .chance _ _ _, _, .here => rfl
  | .decision y t, hc, .cons (.dec b) q => by
      have hb : Covers c (t b) := hc.under ⟨.cons (.dec b) .here, rfl⟩
      have e := degree_carried_lbods h g ε ways hb q
      have k := lbods_path (ag := ag) (G := G) ε (fun b => carried c g (t b)) (ways y b)
        (play c g ways q)
      refine (lbods_cons (ag := ag') (G := C) (fun o => ε (g o)) (.dec b) q).trans ?_
      by_cases hy : ag' y ∈ C
      · refine Eq.trans ?_ (k.1 fun z hz => (h y z hz).2 hy).symm
        rw [ite_eq_left (show (GTree.decision y t).isGdec ag' C = true from decide_eq_true hy)]
        exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (gammaT_carried h g ε hb).symm
          (gammaT_carried h g ε hc).symm) e
      · refine Eq.trans ?_ (k.2 fun z hz hG => hy ((h y z hz).1 hG)).symm
        rw [ite_eq_right (show ¬ (GTree.decision y t).isGdec ag' C = true from fun k =>
          hy (of_decide_eq_true k))]
        exact (zero_add _).trans e
  | .ambiguity _ t, hc, .cons (.amb i) q =>
      (lbods_cons (ag := ag') (G := C) (fun o => ε (g o)) (.amb i) q).trans
        ((congrArg (0 + ·) (degree_carried_lbods h g ε ways
          (hc.under ⟨.cons (.amb i) .here, rfl⟩) q)).trans
          (lbods_cons (ag := ag) (G := G) ε (t := carried c g (.ambiguity _ t)) (.amb i)
            (play c g ways q)).symm)
  | .chance _ p t, hc, .cons (.chn i) q =>
      (lbods_cons (ag := ag') (G := C) (fun o => ε (g o)) (.chn i) q).trans
        ((congrArg (0 + ·) (degree_carried_lbods h g ε ways
          (hc.under ⟨.cons (.chn i) .here, rfl⟩) q)).trans
          (lbods_cons (ag := ag) (G := G) ε (t := carried c g (.chance _ p t)) (.chn i)
            (play c g ways q)).symm)

end Plans

end Entity

end SafeAgents

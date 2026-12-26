import SafeAgents.Resp.UnfoldLike

/-!
# Every resolution of the unfolded tree belongs to a resolution per history (task 4.1)

`SafeAgents/Resp/UnfoldLike.lean` compares the tree under the resolution `treeRes ρ` with the closed
model under `ρ`.  Here the correspondence `ρ ↦ treeRes ρ` is shown to reach every resolution of
the tree of a well-formed model (`treeRes_surj`; the menus have no repetitions, so distinct
successors of a node have distinct histories).  Hence, for every outcome set and every pure
profile,

* `range_like_treeView`: the likelihoods in the tree, over all its resolutions of ambiguity, are
  exactly the probabilities in the closed model, over all resolutions per history;
* `isLeast_rmin_like_treeView`, `isGreatest_rmax_like_treeView`: the library's extreme values
  over the resolutions (`rmin`, `rmax`) are the least and the greatest probability in the closed
  model.
-/

namespace SafeAgents.Resp

/-! ### Resolutions of contracted nodes: congruence and surjectivity -/

section Combinators

variable {K : Type} {Sg : Responsibility.Sig} {O α : Type}

/-- `resGet` reads the resolutions of the entries of the list only.

* `K`, `[Zero K]`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resGet`
* `g`, `g'`: two families of resolutions
* `xs`: the list

For a list `xs` on whose entries `g` and `g'` agree, and a position `i` (the unnamed arguments),
the result is `resGet rd g xs i = resGet rd g' xs i`. -/
theorem resGet_congr [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} {g g' : (a : α) → Responsibility.Res (f a).2} :
    ∀ (xs : List α), (∀ a ∈ xs, g a = g' a) → ∀ i, resGet rd g xs i = resGet rd g' xs i
  | [], _, _ => rfl
  | a :: _, h, 0 => h a List.mem_cons_self
  | _ :: l, h, i + 1 => resGet_congr rd l (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

/-- `resGetA` reads the resolutions of the entries of the list only.

* `K`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resGetA`
* `g`, `g'`: two families of resolutions
* `xs`: the list

For a list `xs` on whose entries `g` and `g'` agree, and a position `i` (the unnamed arguments),
the result is `resGetA rd g xs i = resGetA rd g' xs i`. -/
theorem resGetA_congr {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} {g g' : (a : α) → Responsibility.Res (f a)} :
    ∀ (xs : List α), (∀ a ∈ xs, g a = g' a) → ∀ i, resGetA rd g xs i = resGetA rd g' xs i
  | [], _, _ => rfl
  | a :: _, h, 0 => h a List.mem_cons_self
  | _ :: l, h, i + 1 => resGetA_congr rd l (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

/-- `resChance` reads the resolutions of the entries of the list only.

* `K`, `[Zero K]`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resChance`
* `g`, `g'`: two families of resolutions
* `xs`: the list

For a list `xs` on whose entries `g` and `g'` agree (the unnamed arguments), the result is
`resChance rd g xs = resChance rd g' xs`. -/
theorem resChance_congr [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} {g g' : (a : α) → Responsibility.Res (f a).2} :
    ∀ (xs : List α), (∀ a ∈ xs, g a = g' a) → resChance rd g xs = resChance rd g' xs
  | [], _ => rfl
  | [a], h => h a List.mem_cons_self
  | a :: b :: l, h => funext fun i => resGet_congr rd (a :: b :: l) h i.val

/-- every family of resolutions at the positions of a list without repetitions comes from a
family on the entries.

* `K`, `[Zero K]`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resGet`
* `xs`: the list

For a list `xs` without repetitions and resolutions `r i` at its positions (the unnamed
arguments), the result is a family `g` with `resGet rd g xs i = r i` at every position. -/
theorem resGet_surj [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} :
    ∀ (xs : List α), xs.Nodup →
      ∀ r : (i : ℕ) → i < xs.length → Responsibility.Res ((xs.map f).getD i (0, d)).2,
        ∃ g : (a : α) → Responsibility.Res (f a).2, ∀ i hi, resGet rd g xs i = r i hi
  | [], _, _ => ⟨fun a => Responsibility.Res.default _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, hnd, r => by
      classical
      obtain ⟨g', hg'⟩ := resGet_surj rd l (List.nodup_cons.1 hnd).2
        fun i hi => r (i + 1) (Nat.succ_lt_succ hi)
      let r₀ : Responsibility.Res (f a).2 := r 0 (Nat.succ_pos _)
      let g : (b : α) → Responsibility.Res (f b).2 := fun b =>
        if h : a = b then cast (congrArg (fun c => Responsibility.Res (f c).2) h) r₀ else g' b
      refine ⟨g, ?_⟩
      rintro (_ | i) hi
      · exact dite_eq_left rfl
      · rw [← hg' i (Nat.lt_of_succ_lt_succ hi)]
        refine resGet_congr rd l (fun b hb => ?_) i
        exact dite_eq_right fun h : a = b => (List.nodup_cons.1 hnd).1 (h.symm ▸ hb)

/-- the same for lists of trees.

* `K`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resGetA`
* `xs`: the list

For a list `xs` without repetitions and resolutions `r i` at its positions (the unnamed
arguments), the result is a family `g` with `resGetA rd g xs i = r i` at every position. -/
theorem resGetA_surj {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} :
    ∀ (xs : List α), xs.Nodup →
      ∀ r : (i : ℕ) → i < xs.length → Responsibility.Res ((xs.map f).getD i d),
        ∃ g : (a : α) → Responsibility.Res (f a), ∀ i hi, resGetA rd g xs i = r i hi
  | [], _, _ => ⟨fun a => Responsibility.Res.default _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, hnd, r => by
      classical
      obtain ⟨g', hg'⟩ := resGetA_surj rd l (List.nodup_cons.1 hnd).2
        fun i hi => r (i + 1) (Nat.succ_lt_succ hi)
      let r₀ : Responsibility.Res (f a) := r 0 (Nat.succ_pos _)
      let g : (b : α) → Responsibility.Res (f b) := fun b =>
        if h : a = b then cast (congrArg (fun c => Responsibility.Res (f c)) h) r₀ else g' b
      refine ⟨g, ?_⟩
      rintro (_ | i) hi
      · exact dite_eq_left rfl
      · rw [← hg' i (Nat.lt_of_succ_lt_succ hi)]
        refine resGetA_congr rd l (fun b hb => ?_) i
        exact dite_eq_right fun h : a = b => (List.nodup_cons.1 hnd).1 (h.symm ▸ hb)

/-- every resolution of a contracted chance node without repeated entries is a `resChance`.

* `K`, `[Zero K]`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resChance`
* `hd`: the hypothesis that the default tree has the single resolution `rd`
* `xs`: the list

For a list `xs` without repetitions and a resolution `r` of `mkChance d (xs.map f)` (the unnamed
arguments), the result is a family `g` with `resChance rd g xs = r`. -/
theorem resChance_surj [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    (hd : ∀ r, r = rd) {f : α → K × Responsibility.GTree Sg O K} :
    ∀ (xs : List α), xs.Nodup → ∀ r : Responsibility.Res (mkChance d (xs.map f)),
      ∃ g : (a : α) → Responsibility.Res (f a).2, resChance rd g xs = r
  | [], _, r => ⟨fun a => Responsibility.Res.default _, (hd r).symm⟩
  | [a], hnd, r => by
      obtain ⟨g, hg⟩ := resGet_surj rd [a] hnd fun i hi => match i, hi with
        | 0, _ => r
      exact ⟨g, hg 0 Nat.one_pos⟩
  | a :: b :: l, hnd, r => by
      obtain ⟨g, hg⟩ := resGet_surj rd (a :: b :: l) hnd fun i hi => r ⟨i, by simpa using hi⟩
      exact ⟨g, funext fun i => hg i.val (by simpa using i.isLt)⟩

/-- every resolution of a contracted ambiguity node without repeated entries is a `resAmb`.

* `K`, `Sg`, `O`, `α`, `d`, `rd`, `f`: as in `resAmb`
* `hd`: the hypothesis that the default tree has the single resolution `rd`
* `xs`: the list

For a list `xs` without repetitions and a resolution `r` of `mkAmbiguity d (xs.map f)` (the
unnamed arguments), the result is a position `k` and a family `g` with
`resAmb rd g k xs = r`. -/
theorem resAmb_surj {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    (hd : ∀ r, r = rd) {f : α → Responsibility.GTree Sg O K} :
    ∀ (xs : List α), xs.Nodup → ∀ r : Responsibility.Res (mkAmbiguity d (xs.map f)),
      ∃ (k : ℕ) (g : (a : α) → Responsibility.Res (f a)), resAmb rd g k xs = r
  | [], _, r => ⟨0, fun a => Responsibility.Res.default _, (hd r).symm⟩
  | [a], hnd, r => by
      obtain ⟨g, hg⟩ := resGetA_surj rd [a] hnd fun i hi => match i, hi with
        | 0, _ => r
      exact ⟨0, g, hg 0 Nat.one_pos⟩
  | a :: b :: l, hnd, (i, r) => by
      obtain ⟨g, hg⟩ := resGetA_surj rd (a :: b :: l) hnd fun i hi => r ⟨i, by simpa using hi⟩
      refine ⟨i.val, g, Prod.ext ?_ (funext fun j => hg j.val (by simpa using j.isLt))⟩
      exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.isLt))

/-- every resolution of a decision node whose actions have distinct entries is a `resDec`.

* `K`, `Sg`, `O`, `S`, `d`, `rd`, `f`, `y`, `o`: as in `resDec`
* `hd`: the hypothesis that the default tree has the single resolution `rd`
* `ho`: the hypothesis that `o` gives distinct actions to distinct positions
* `r`: a resolution of the decision node

The result is a family `g` with `resDec rd g y o = r`. -/
theorem resDec_surj {S : GameSig} {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    (hd : ∀ r, r = rd) {f : S.A → Responsibility.GTree Sg O K} (y : Sg.Y)
    (o : Sg.Act y → Option S.A) (ho : ∀ i j a, o i = some a → o j = some a → i = j)
    (r : Responsibility.Res (.decision y fun i => match o i with
      | some a => f a
      | none => d)) :
    ∃ g : (a : S.A) → Responsibility.Res (f a), resDec rd g y o = r := by
  classical
  let T : Option S.A → Responsibility.GTree Sg O K := fun q => match q with
    | some a => f a
    | none => d
  let g : (a : S.A) → Responsibility.Res (f a) := fun a =>
    if h : ∃ i, o i = some a then
      cast (congrArg (fun q => Responsibility.Res (T q)) h.choose_spec) (r h.choose)
    else Responsibility.Res.default _
  refine ⟨g, funext fun i => ?_⟩
  have key : ∀ (q : Option S.A) (hq : o i = q),
      resOpt rd g q = cast (congrArg (fun q => Responsibility.Res (T q)) hq) (r i) := by
    rintro (_ | a) hq
    · exact (hd _).symm
    · have hex : ∃ i, o i = some a := ⟨i, hq⟩
      have h1 : resOpt rd g (some a) =
          cast (congrArg (fun q => Responsibility.Res (T q)) hex.choose_spec) (r hex.choose) :=
        dite_eq_left hex
      rw [h1]
      have aux : ∀ (j : Sg.Act y) (hj : o j = some a),
          cast (congrArg (fun q => Responsibility.Res (T q)) hj) (r j) =
            cast (congrArg (fun q => Responsibility.Res (T q)) hq) (r i) := by
        intro j hj
        obtain rfl := ho i j a hq hj
        rfl
      exact aux _ hex.choose_spec
  exact key (o i) rfl

/-- the position does not matter at a node with at most one successor.

* `K`, `Sg`, `O`, `α`, `d`, `rd`, `f`, `g`, `k`: as in `resAmb`
* `xs`: the list, of which the first entry is taken

The result is `resAmb rd g k (xs.take 1) = resAmb rd g 0 (xs.take 1)`. -/
theorem resAmb_take_one {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a)) (k : ℕ)
    (xs : List α) : resAmb rd g k (xs.take 1) = resAmb rd g 0 (xs.take 1) := by
  cases xs <;> rfl

/-- every resolution of an alternative comes from a parameter, if this holds in both cases.

* `K`, `Sg`, `O`, `c`, `A`, `B`: as in `resIte`
* `Z`: the parameters
* `ra`, `rb`: the resolutions of the two trees for a parameter
* `ha`, `hb`: the hypotheses that every resolution of the tree of the case comes from a parameter
* `[Decidable c]`: the decision of `c`
* `r`: a resolution of the ambiguity of the tree

The result is that every resolution of `if c then A else B` is `resIte (ra z) (rb z)` for some
`z`. -/
theorem resIte_surj {Z : Type} {c : Prop} [inst : Decidable c]
    {A B : Responsibility.GTree Sg O K} (ra : Z → Responsibility.Res A)
    (rb : Z → Responsibility.Res B) (ha : c → ∀ r, ∃ z, ra z = r) (hb : ¬ c → ∀ r, ∃ z, rb z = r) :
    ∀ r : Responsibility.Res (if c then A else B), ∃ z, resIte (ra z) (rb z) = r := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

/-- the same for an alternative whose first tree reads the condition.

* `K`, `Sg`, `O`, `c`, `A`, `B`: as in `resDite`
* `Z`: the parameters
* `ra`, `rb`: the resolutions of the two trees for a parameter
* `ha`, `hb`: the hypotheses that every resolution of the tree of the case comes from a parameter
* `[Decidable c]`: the decision of `c`
* `r`: a resolution of the ambiguity of the tree

The result is that every resolution of `if h : c then A h else B` is `resDite (ra z) (rb z)` for
some `z`. -/
theorem resDite_surj {Z : Type} {c : Prop} [inst : Decidable c]
    {A : c → Responsibility.GTree Sg O K} {B : Responsibility.GTree Sg O K}
    (ra : Z → (h : c) → Responsibility.Res (A h)) (rb : Z → Responsibility.Res B)
    (ha : ∀ h : c, ∀ r, ∃ z, ra z h = r) (hb : ¬ c → ∀ r, ∃ z, rb z = r) :
    ∀ r : Responsibility.Res (if h : c then A h else B), ∃ z, resDite (ra z) (rb z) = r := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

end Combinators

/-! ### Resolutions of the unfolding -/

section TreeRes

variable {S : GameSig} {X K : Type} [Field K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

/-- the canonical form of a weighted list has no repeated entry.

* `K`, `[Field K]`, `[DecidableEq K]`: the scalars, their arithmetic and equality test
* `α`, `[DecidableEq α]`: the points and their equality test
* `d`: the weighted list

The result is that the entries of `d.normal` are distinct. -/
theorem nodup_normal_entries {α : Type} [DecidableEq α] (d : FinDist K α) :
    d.normal.entries.Nodup :=
  (List.nodup_dedup d.support).map fun _ _ h => congrArg Prod.fst h

/-- every resolution of the part after an action comes from resolutions per history after the
move, if this holds for the unfoldings after the move.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`, `a`: as in `unfoldAfter`
* `ih`: the hypothesis for the unfolding after every move
* `r`: a resolution of `unfoldAfter … a`

The result is a resolution `ρ₃ x'` per history for every landing state `x'` with
`resAfter x e y (fun m => treeRes … n (ρ₃ m.dst) (h ++ [m]) m.dst) a = r`. -/
theorem resAfter_surj {n : ℕ} {h : List (Move S X)} (x : X) (e : S.E) (y : X) (a : S.A)
    (ih : ∀ (m : Move S X) (r : Responsibility.Res (unfold G opened π occ n (h ++ [m]) m.dst)),
      ∃ ρ, treeRes G opened π occ n ρ (h ++ [m]) m.dst = r)
    (r : Responsibility.Res (unfoldAfter G opened π occ n h x e y a)) :
    ∃ ρ₃ : X → HistRes S X,
      resAfter x e y (fun m => treeRes G opened π occ n (ρ₃ m.dst) (h ++ [m]) m.dst) a = r := by
  obtain ⟨g, hg⟩ := resChance_surj (d := .outcome h) () (fun _ => rfl)
    (f := fun xw : X × K =>
      (xw.2, unfold G opened π occ n (h ++ [(⟨x, e, y, a, xw.1⟩ : Move S X)]) xw.1))
    (G.land e y a).normal.entries (nodup_normal_entries _) r
  choose ρ₃ hρ using fun xw : X × K => ih ⟨x, e, y, a, xw.1⟩ (g xw)
  refine ⟨fun x' => ρ₃ (x', (G.land e y a).weight x'), ?_⟩
  rw [← hg]
  refine resChance_congr _ _ fun xw hxw => ?_
  simp only [FinDist.normal, List.mem_map] at hxw
  obtain ⟨x', -, rfl⟩ := hxw
  exact hρ _

/-- every resolution of the node of a mover is a `resNode`, if the menu has no repetitions.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `hnd`: the hypothesis that the menu at the draw has no repetitions
* `r`: a resolution of `unfoldNode … e y`

The result is a position `k` and a family `ra` of resolutions of the parts after the actions
with `resNode k ra = r`. -/
theorem resNode_surj {n : ℕ} {h : List (Move S X)} {x : X} {e : S.E} {y : X}
    (hnd : (G.menuAt e y).Nodup)
    (r : Responsibility.Res (unfoldNode G opened π occ n h x e y)) :
    ∃ (k : ℕ) (ra : (a : S.A) → Responsibility.Res (unfoldAfter G opened π occ n h x e y a)),
      resNode k ra = r := by
  have hd : ∀ r : Responsibility.Res (Responsibility.GTree.outcome h :
      Responsibility.GTree (treeSig S occ) (List (Move S X)) K), r = () := fun _ => rfl
  have h1 : ((G.menuAt e y).take 1).Nodup := hnd.sublist (List.take_sublist _ _)
  have hone : ∀ r : Responsibility.Res (mkAmbiguity (.outcome h)
      (((G.menuAt e y).take 1).map (unfoldAfter G opened π occ n h x e y))),
      ∃ ra, resAmb (d := .outcome h) () ra 0 ((G.menuAt e y).take 1) = r := fun r => by
    obtain ⟨k, ra, hr⟩ := resAmb_surj _ hd _ h1 r
    exact ⟨ra, (resAmb_take_one _ ra k _).symm.trans hr⟩
  revert r
  unfold unfoldNode resNode
  generalize S.kind (S.owner e) = kd
  cases kd with
  | ambiguity => exact fun r => resAmb_surj _ hd _ hnd r
  | chance => exact fun r => ⟨0, hone r⟩
  | player =>
      refine fun r => ⟨0, resIte_surj (c := G.isDecision opened e y = true) _ _
        (fun _ => resDite_surj (c := G.label e y ∈ occ) _ _ (fun hl r => ?_) fun _ r => ?_)
        (fun _ => resIte_surj (c := opened (S.owner e) = true) _ _ (fun _ => hone)
          fun _ r => ?_) r⟩
      · refine resDec_surj _ hd _ _ (fun i j a hi hj => ?_) r
        have hlt : i.val < (G.menuAt e y).length := (List.getElem?_eq_some_iff.1 hi).1
        exact Fin.ext ((List.Nodup.getElem?_inj hlt hnd).1 (hi.trans hj.symm))
      · exact ⟨fun a => Responsibility.Res.default _, rfl⟩
      · obtain ⟨g, hg⟩ := resChance_surj (d := .outcome h) () (fun _ => rfl)
          (f := fun aw : S.A × K => (aw.2, unfoldAfter G opened π occ n h x e y aw.1))
          (π e (G.infoAt e y)).normal.entries (nodup_normal_entries _) r
        refine ⟨fun a => g (a, (π e (G.infoAt e y)).weight a), ?_⟩
        rw [← hg]
        refine resChance_congr _ _ fun aw haw => ?_
        simp only [FinDist.normal, List.mem_map] at haw
        obtain ⟨a, -, rfl⟩ := haw
        rfl

/-- **Every resolution of the unfolded tree of a well-formed model belongs to a resolution of
ambiguity per history** (task 4.1, question B6).

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `hG`: the hypothesis that `G` is well formed; only the menus without repetitions are used
* `n`: the fuel
* `h`: the history so far
* `x`: the state
* `r`: a resolution of the ambiguity of the tree

For a fuel `n`, a history `h`, a state `x` and a resolution `r` of `unfold G opened π occ n h x`
(the unnamed arguments), the result is a resolution `ρ` per history with
`treeRes G opened π occ n ρ h x = r`. -/
theorem treeRes_surj [LinearOrder K] (hG : G.WF) :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X)
      (r : Responsibility.Res (unfold G opened π occ n h x)),
      ∃ ρ : HistRes S X, treeRes G opened π occ n ρ h x = r
  | 0, _, _, _ => ⟨fun _ _ _ => 0, rfl⟩
  | n + 1, h, x, r => by
      classical
      obtain ⟨g, hg⟩ := resChance_surj (d := .outcome h) () (fun _ => rfl)
        (f := fun pw : (S.E × X) × K => (pw.2, unfoldNode G opened π occ n h x pw.1.1 pw.1.2))
        (G.pre x).normal.entries (nodup_normal_entries _) r
      have hnode : ∀ p : S.E × X, ∃ (k : ℕ) (ρ₂ : S.A → X → HistRes S X),
          (G.pre x).Charges p →
            resNode k (fun a => resAfter x p.1 p.2
              (fun m => treeRes G opened π occ n (ρ₂ a m.dst) (h ++ [m]) m.dst) a) =
              g (p, (G.pre x).weight p) := by
        intro p
        by_cases hp : (G.pre x).Charges p
        · obtain ⟨k, ra, hra⟩ := resNode_surj G opened π occ (hG.menu_ok x p hp).2
            (g (p, (G.pre x).weight p))
          choose ρ₂ hρ₂ using fun a => resAfter_surj G opened π occ x p.1 p.2 a
            (fun m r => treeRes_surj hG n (h ++ [m]) m.dst r) (ra a)
          exact ⟨k, ρ₂, fun _ => by rw [← hra]; exact congrArg _ (funext hρ₂)⟩
        · exact ⟨0, fun _ _ _ _ _ => 0, fun h => absurd h hp⟩
      choose kk ρ₂ hρ using hnode
      refine ⟨fun h' => match h' with
        | [] => fun e y => kk (e, y)
        | m :: h'' => ρ₂ (m.e, m.y) m.a m.dst h'', ?_⟩
      rw [← hg]
      refine resChance_congr _ _ fun pw hpw => ?_
      have hc := charges_of_mem_normal hpw
      simp only [FinDist.normal, List.mem_map] at hpw
      obtain ⟨p, -, rfl⟩ := hpw
      exact hρ p hc

end TreeRes

/-! ### Attained and extreme values -/

section Attained

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **the likelihoods attained over the resolutions of ambiguity agree** (task 4.1): those of the
tree view, over all its resolutions, are the probabilities in the closed model, over all
resolutions per history.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `ε`, `[DecidablePred ε]`: the outcome set, a set of histories, and its decision
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `Gr`: the group of movers whose labels play `σ`
* `σ`, `τ`: the pure profiles of the group and of the other opened movers

The result is `{like (treeView …) r | r} = {closedLike … κ ε ρ (rank x₀) [] x₀ | ρ}` for the
profile `κ` in force: `σ` on the labels owned by the group, `τ` on the others. -/
theorem range_like_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) :
    (Set.range fun r : Responsibility.Res (treeView G opened π x₀) =>
      Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
        (treeView G opened π x₀) r) =
      Set.range fun ρ : HistRes S X =>
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) ε ρ
          (G.rank x₀) [] x₀ := by
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨ρ, rfl⟩ := treeRes_surj G opened π _ hG _ [] x₀ r
    exact ⟨ρ, (like_treeView G opened π ε hG hπ x₀ Gr σ τ ρ).symm⟩
  · rintro ⟨ρ, rfl⟩
    exact ⟨_, like_treeView G opened π ε hG hπ x₀ Gr σ τ ρ⟩

/-- **the least likelihood over the resolutions of the tree view** is the least probability in the
closed model over the resolutions per history.

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `σ`, `τ`: as in
  `range_like_treeView`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is that the library's `rmin` of the likelihood over the resolutions of the view is the
least element of `{closedLike … κ ε ρ (rank x₀) [] x₀ | ρ}`. -/
theorem isLeast_rmin_like_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) :
    IsLeast (Set.range fun ρ : HistRes S X =>
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) ε ρ
          (G.rank x₀) [] x₀)
      (Responsibility.rmin (treeView G opened π x₀) fun r =>
        Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
          (treeView G opened π x₀) r) := by
  rw [← range_like_treeView G opened π ε hG hπ x₀ Gr σ τ]
  obtain ⟨r, -, hr⟩ := Responsibility.exists_lmin_eq
    (fun r => Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
      (treeView G opened π x₀) r) (treeView G opened π x₀).allRes_ne_nil
  refine ⟨⟨r, hr.symm⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact Responsibility.lmin_le _ (Responsibility.GTree.mem_allRes _ r)

/-- **the greatest likelihood over the resolutions of the tree view** is the greatest probability
in the closed model over the resolutions per history.

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `σ`, `τ`: as in
  `range_like_treeView`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is that the library's `rmax` of the likelihood over the resolutions of the view is the
greatest element of `{closedLike … κ ε ρ (rank x₀) [] x₀ | ρ}`. -/
theorem isGreatest_rmax_like_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) :
    IsGreatest (Set.range fun ρ : HistRes S X =>
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) ε ρ
          (G.rank x₀) [] x₀)
      (Responsibility.rmax (treeView G opened π x₀) fun r =>
        Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
          (treeView G opened π x₀) r) := by
  rw [← range_like_treeView G opened π ε hG hπ x₀ Gr σ τ]
  obtain ⟨r, -, hr⟩ := Responsibility.exists_lmax_eq
    (fun r => Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
      (treeView G opened π x₀) r) (treeView G opened π x₀).allRes_ne_nil
  refine ⟨⟨r, hr.symm⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact Responsibility.le_lmax _ (Responsibility.GTree.mem_allRes _ r)

end Attained

end SafeAgents.Resp

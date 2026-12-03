import Responsibility.Results.Gate_odrsuw_xky
import Responsibility.Results.Sweep12Q
import Responsibility.Results.Variant_odrspuw_CI
import Responsibility.Results.SweepDom

/-!
# (DomZeroCI) for odrsuw.xky (7zq)

odrsuw.xky is the maximum of `odrsuw.z` (below odrsuw.t, which has (DomZeroCI)) and of the
augmentation `1` at harmful outcomes of positive probability, active only when the group has a
clean safe strategy.  A safe strategy has likelihood `0` in every scenario
(`like_eq_zero_of_safe`), so a strategy minimising the likelihood at the root in every scenario
(the hypothesis of (DomZeroCI)) has likelihood `0` too; but a harmful outcome of positive
probability that follows it gives a positive likelihood in the scenario that leads to it
(`Path.toRes`, `Path.reachable_toRes`, `like_pos_of_reachable`).  So the augmentation vanishes at
the outcomes of a dominant strategy: `odrsuw_xky_DomZeroCI`.
-/

namespace Responsibility



variable {S : Sig} {O : Type}

/-- the resolution that follows the ambiguity choices of a path -/
def Path.toRes : {t : GTree S O ℚ} → Path t → Res t
  | .outcome _, .here => ()
  | .decision _ child, .here => fun b => Res.default (child b)
  | .ambiguity ι child, .here => (ι.default, fun i => Res.default (child i))
  | .chance _ _ child, .here => fun i => Res.default (child i)
  | .decision _ child, .cons (.dec a) q => fun b =>
      if h : b = a then h ▸ q.toRes else Res.default (child b)
  | .ambiguity _ child, .cons (.amb j) q => (j, fun i =>
      if h : i = j then h ▸ q.toRes else Res.default (child i))
  | .chance _ _ child, .cons (.chn j) q => fun i =>
      if h : i = j then h ▸ q.toRes else Res.default (child i)

theorem Path.toRes_dec {y : S.Y} {child : S.Act y → GTree S O ℚ} (a : S.Act y)
    (q : Path (Step.dec (child := child) a).target) :
    (Path.toRes (t := .decision y child) (.cons (.dec a) q)) a = q.toRes := by
  show (if h : a = a then h ▸ q.toRes else Res.default (child a)) = q.toRes
  rw [dif_pos rfl]

theorem Path.toRes_amb {ι : Ix} {child : ι.T → GTree S O ℚ} (j : ι.T) (q : Path (child j)) :
    Path.toRes (t := .ambiguity ι child) (.cons (.amb j) q) =
      (j, fun i => if h : i = j then h ▸ q.toRes else Res.default (child i)) := rfl

theorem Path.toRes_chn {ι : Ix} {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ} (j : ι.T)
    (q : Path (Step.chn (p := p) (child := child) j).target) :
    (Path.toRes (t := .chance ι p child) (.cons (.chn j) q)) j = q.toRes := by
  show (if h : j = j then h ▸ q.toRes else Res.default (child j)) = q.toRes
  rw [dif_pos rfl]

theorem Path.toRes_amb2 {ι : Ix} {child : ι.T → GTree S O ℚ} (j : ι.T)
    (q : Path (Step.amb (child := child) j).target) :
    (Path.toRes (t := .ambiguity ι child) (.cons (.amb j) q)).2 j = q.toRes := by
  show (if h : j = j then h ▸ q.toRes else Res.default (child j)) = q.toRes
  rw [dif_pos rfl]

/-- a path with positive probability is reachable, for the group of everybody, under its own
resolution -/
theorem Path.reachable_toRes (τ : Profile S) :
    ∀ {t : GTree S O ℚ} (q : Path t), q.posProb = true →
      Path.reachable (fun _ => ()) ({()} : Finset Unit) τ q.toRes q = true
  | .outcome _, .here, _ => rfl
  | .decision _ _, .here, _ => rfl
  | .ambiguity _ _, .here, _ => rfl
  | .chance _ _ _, .here, _ => rfl
  | .decision y child, .cons (.dec a) q, h => by
      have e := Path.toRes_dec (child := child) a q
      have ih := Path.reachable_toRes τ q h
      rw [← e] at ih
      exact (Bool.and_eq_true _ _).mpr ⟨by simp, ih⟩
  | .ambiguity _ child, .cons (.amb j) q, h => by
      have e := Path.toRes_amb2 (child := child) j q
      have ih := Path.reachable_toRes τ q h
      rw [← e] at ih
      exact (Bool.and_eq_true _ _).mpr ⟨by simp [Path.toRes], ih⟩
  | .chance ι p child, .cons (.chn j) q, h => by
      have h' : (decide (0 < p j) && q.posProb) = true := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      have e := Path.toRes_chn (p := p) (child := child) j q
      have ih := Path.reachable_toRes τ q h'.2
      rw [← e] at ih
      exact (Bool.and_eq_true _ _).mpr ⟨by simpa using h'.1, ih⟩

theorem Path.follows_empty {I : Type} [DecidableEq I] (ag : OwnerMap S I) (σ : Profile S) :
    ∀ {t : GTree S O ℚ} (q : Path t), q.follows ag ∅ σ = true
  | _, .here => rfl
  | .decision _ _, .cons (.dec _) q => by
      simp only [Path.follows, Finset.notMem_empty, decide_false, Bool.not_false, Bool.true_or,
        Bool.true_and]
      exact Path.follows_empty ag σ q
  | .ambiguity _ _, .cons (.amb _) q => Path.follows_empty ag σ q
  | .chance _ _ _, .cons (.chn _) q => Path.follows_empty ag σ q

section like
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (σ τ : Profile S)

/-- a harmful outcome that the profiles reach gives a positive likelihood -/
theorem like_pos_of_reachable :
    ∀ {t : GTree S O ℚ}, t.WF → ∀ (r : Res t) (q : Path t), q.subtree.isOutcome = true →
      q.inEvent ε → q.follows ag G σ = true → Path.reachable ag G τ r q = true →
      0 < like ag G ε σ τ t r
  | .outcome o, _, _, .here, _, hev, _, _ => by
      obtain ⟨o', ho, he⟩ := hev
      cases ho
      simp [like, he]
  | .decision y child, hT, r, .here, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .ambiguity _ _, _, _, .here, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .chance _ _ _, _, _, .here, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .decision y child, hT, r, .cons (.dec a) q, hq, hev, hf, hr => by
      have hf' : ((!decide (ag y ∈ G) || decide (a = σ y)) && q.follows ag G σ) = true := hf
      have hr' : ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q) = true := hr
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hf' hr'
      have ha : (if ag y ∈ G then σ y else τ y) = a := by
        by_cases hy : ag y ∈ G
        · rw [if_pos hy]
          rcases hf'.1 with h | h
          · exact absurd hy h
          · exact h.symm
        · rw [if_neg hy]
          rcases hr'.1 with h | h
          · exact absurd h hy
          · exact h
      simp only [like]
      rw [ha]
      exact like_pos_of_reachable (hT.decision a) (r a) q hq hev hf'.2 hr'.2
  | .ambiguity _ child, hT, (i, r), .cons (.amb j) q, hq, hev, hf, hr => by
      have hr' : (decide (i = j) && Path.reachable ag G τ (r j) q) = true := hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
      obtain ⟨rfl, hr2⟩ := hr'
      simp only [like]
      exact like_pos_of_reachable (hT.ambiguity i) (r i) q hq hev hf hr2
  | .chance ι p child, hT, r, .cons (.chn j) q, hq, hev, hf, hr => by
      have hr' : (decide (0 < p j) && Path.reachable ag G τ (r j) q) = true := hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
      have hpos := mul_pos hr'.1 (like_pos_of_reachable (hT.chance.2.2 j) (r j) q hq hev hf hr'.2)
      simp only [like]
      refine lt_of_lt_of_le hpos (List.single_le_sum (fun x hx => ?_) _
        (List.mem_map_of_mem (Ix.mem_elems _ j)))
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hT.chance.1 i) (like_nonneg ag G ε σ τ _ (hT.chance.2.2 i) (r i))

end like

/-- **odrsuw.xky has (DomZeroCI)** -/
theorem odrsuw_xky_DomZeroCI : (odrsuw_xky ℚ).DomZeroCI := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hf
  have h7z : (odrsuw_xk ℚ).Rb S ag T ε G q = 0 :=
    le_antisymm ((odrsuw_xk_le_odrsuw_t S ag T ε G q).trans
      (odrsuw_t_DomZeroCI S ag T hT ε G hc σ hs q hq hf).le) (odrsuw_xk_Rb_nonneg S ag T ε G q)
  rw [odrsuw_xky_Rb, h7z]
  by_cases hu : (odrsuw_xkw ℚ).unavoidable ag T ε G = 0
  · rw [if_pos hu]
    obtain ⟨τ₀, hτ₀⟩ := (odrsuw_xkw_clean_iff S ag T ε G).1 hu
    have hnot : ¬ (q.inEvent ε ∧ q.posProb = true) := by
      rintro ⟨hev, hpos⟩
      rcases G.eq_empty_or_nonempty with hG | hne
      · subst hG
        have : q.follows ag ∅ τ₀ = true := Path.follows_empty ag τ₀ q
        exact (hτ₀ q hq this).2 hev
      · -- the scenario that leads to `q`
        let τ : Profile S := q.histProfile S.defaultProfile
        have hr : Path.reachable ag G τ q.toRes q = true :=
          Path.reachable_of_hist (fun _ => ()) ({()} : Finset Unit) ag G τ τ q.toRes q
            (Path.reachable_toRes τ q hpos) fun x hx _ _ hs' =>
              Path.histProfile_at S.defaultProfile hT q x hx hs'
        have hlpos := like_pos_of_reachable ag G ε σ τ hT q.toRes q hq hev hf hr
        have hdom := hs G subset_rfl hne τ q.toRes
        have h0 : like ag G ε τ₀ τ T q.toRes = 0 :=
          like_eq_zero_of_safe ag G ε τ₀ τ T q.toRes fun q' hq' hf' => (hτ₀ q' hq' hf').2
        have := pmin_le (fun σ' => like ag G ε σ' τ T q.toRes) τ₀
        rw [← hdom, h0] at this
        linarith
    rw [if_neg hnot, max_self]
  · rw [if_neg hu, max_self]

end Responsibility

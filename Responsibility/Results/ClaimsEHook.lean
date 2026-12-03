import Responsibility.Results.ClaimsHookQ

/-!
# odrsuw's values of `k` in the hook tree (`paper_v2/CLAIMS.md`, X11)

`ClaimsHookQ.lean` has `k`'s values for odrsuw.t (`odrsuw_t_k_q`) and `ClaimsHookQik.lean` /
`Weighted*` those of eodpsuw.t (`eodpsuw_t_k_q`).  Here the same values for odrsuw itself
(variant 6, `odrsuw ownerInfos`), for every `q ∈ (0, 1]`, with and without the board:
`k` gets `1` at `v7` (stayed in scope after `j` exploited) and `0` at `v6` (reported).
For `q ∈ (0, 1)` the values transfer from `q = 1/4` (`Rb_odrsuw_transport_eq_lab`); `q = 1` is a
kernel computation.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open GTree

namespace Examples.Hook

theorem odrsuw_k_v7_4 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 := by decide +kernel
theorem odrsuw_k_v6_4 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v6 _) = 0 := by decide +kernel
theorem odrsuw_kN_v7_4 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 := by decide +kernel
theorem odrsuw_kN_v6_4 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 := by decide +kernel
theorem odrsuw_k_v7_1 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gk (v7 _) = 1 := by decide +kernel
theorem odrsuw_k_v6_1 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gk (v6 _) = 0 := by decide +kernel
theorem odrsuw_kN_v7_1 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 := by decide +kernel
theorem odrsuw_kN_v6_1 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v6N _) = 0 := by decide +kernel

theorem odrsuw_B_of {G : Finset (Fin 3)} (hG : 0 ∉ G) (c : ℚ) (x : {L : Type} → [Field L] → [LinearOrder L] →
      [IsStrictOrderedRing L] → (q : L) → Path (TBK q))
    (hx : ∀ q : K, (shB q).transport (x (1/4)) = x q)
    (hX : ∀ (p : ℚ) (q : K), (shBX p q).transport (x p) = x q)
    (h4 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε G (x _) = c)
    (h1v : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε G (x 1) = c)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) : (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε G (x q) = c := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · show Rb_odrsuw ownerInfo agB G ε (TBK q) (x q) = c
    rw [← hx q, Rb_odrsuw_transport_eq_lab agB G ε (shB q) wfB4K (wfTB q h0.le h1.le)
      (posB _ (by norm_num) (by norm_num)) (posB q h0 h1) (lipB G hG)]
    show (odrsuw (ownerInfos K)).Rb SgB agB (TBK (1/4)) ε G (x (1/4)) = c
    rw [← hX (1/4) (1/4 : K), castB (odrsuw_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact congrArg _ h4
  · rw [← hX 1 (1 : K), castB (odrsuw_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact congrArg _ h1v

theorem odrsuw_N_of {G : Finset (Fin 3)} (hG : 0 ∉ G) (c : ℚ) (x : {L : Type} → [Field L] → [LinearOrder L] →
      [IsStrictOrderedRing L] → (q : L) → Path (TNK q))
    (hx : ∀ q : K, (shN q).transport (x (1/4)) = x q)
    (hX : ∀ (p : ℚ) (q : K), (shNX p q).transport (x p) = x q)
    (h4 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε G (x _) = c)
    (h1v : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε G (x 1) = c)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) : (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε G (x q) = c := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · show Rb_odrsuw ownerInfo agN G ε (TNK q) (x q) = c
    rw [← hx q, Rb_odrsuw_transport_eq_lab agN G ε (shN q) wfN4K (wfTN q h0.le h1.le)
      (posN _ (by norm_num) (by norm_num)) (posN q h0 h1) (lipN G hG)]
    show (odrsuw (ownerInfos K)).Rb SgN agN (TNK (1/4)) ε G (x (1/4)) = c
    rw [← hX (1/4) (1/4 : K), castN (odrsuw_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact congrArg _ h4
  · rw [← hX 1 (1 : K), castN (odrsuw_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact congrArg _ h1v

/-- **(X11)** odrsuw charges `k` with `1` at `v7` and `0` at `v6`, with and without the board,
for every `q ∈ (0, 1]`: the values of odrsuw.t (`odrsuw_t_k_q`) and eodpsuw.t (`eodpsuw_t_k_q`) -/
theorem odrsuw_k_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gk (v7K q) = 1 ∧
      (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gk (v6K q) = 0 ∧
      (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk (v7NK q) = 1 ∧
      (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk (v6NK q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using odrsuw_B_of hGk 1 v7K tr_v7 (fun _ _ => rfl) odrsuw_k_v7_4 odrsuw_k_v7_1 q h0 h1
  · simpa using odrsuw_B_of hGk 0 v6K tr_v6 (fun _ _ => rfl) odrsuw_k_v6_4 odrsuw_k_v6_1 q h0 h1
  · simpa using odrsuw_N_of hGk 1 v7NK tr_v7N (fun _ _ => rfl) odrsuw_kN_v7_4 odrsuw_kN_v7_1 q h0 h1
  · simpa using odrsuw_N_of hGk 0 v6NK tr_v6N (fun _ _ => rfl) odrsuw_kN_v6_4 odrsuw_kN_v6_1 q h0 h1

end Examples.Hook

end Responsibility

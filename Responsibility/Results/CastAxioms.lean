import Responsibility.Results.CastMap
import Responsibility.Results.SweepPCont

/-!
# Axioms are pulled back along an order embedding

For `hc : R.IsCast φ R'` with `φ` strictly monotone, every axiom `Ax` of the catalogue that
quantifies over trees, groups and positions and compares values satisfies
`R'.Ax → R.Ax` (`RF.IsCast.ga`, `RF.IsCast.nur`, …): an instance over `K` is read on the
image tree `T.mapP φ` over `L`, and `φ` reflects equalities and inequalities.  So a rational
counterexample `¬ R.Ax` refutes `R'.Ax` over every ordered field (`RF.IsCast.not_ga`, …).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

namespace GTree.SameShape

theorem noUncertainty_eq : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.noUncertainty = t.noUncertainty
  | _, _, .outcome _ => rfl
  | _, _, .decision _ h => by
      simp only [GTree.noUncertainty]
      exact congrArg (List.all _) (funext fun a => noUncertainty_eq (h a))
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

theorem outcome?_eq : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    (Path.here : Path t').outcome? = (Path.here : Path t).outcome?
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

theorem outcome?_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t) :
    (h.transport q).outcome? = q.outcome? :=
  (h.sub q).outcome?_eq

theorem inEvent_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (ε : Event O)
    [DecidablePred ε] (q : Path t) : (h.transport q).inEvent ε ↔ q.inEvent ε := by
  unfold Path.inEvent
  rw [h.outcome?_transport]

theorem decPrefixes_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t) :
    (h.transport q).decPrefixes =
      q.decPrefixes.map fun x => ⟨h.transport x.1, (h.sub x.1).stepFwd x.2⟩ := by
  have e : (h.transport q).prefixes =
      q.prefixes.map fun x => ⟨h.transport x.1, (h.sub x.1).stepFwd x.2⟩ := by
    simpa using h.map_prefixes (fun x => x) q
  unfold Path.decPrefixes
  rw [e, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  exact h.isDecision_transport x.1

end GTree.SameShape

open GTree.SameShape

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

section values
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T : GTree S O K} (hT : T.WF)
  (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T)
include hT

theorem rb : R'.Rb S ag (T.mapP φ) ε G ((ofMapP φ T).transport p) = φ (R.Rb S ag T ε G p) :=
  (hc S ag T _ (ofMapP φ T) (ofMapP_isMap φ T) ε G p).1
theorem rf : R'.Rf S ag (T.mapP φ) ε G ((ofMapP φ T).transport p) = φ (R.Rf S ag T ε G p) :=
  (hc S ag T _ (ofMapP φ T) (ofMapP_isMap φ T) ε G p).2

end values

omit hc in
theorem wf {T : GTree S O K} (hT : T.WF) : (T.mapP φ).WF := (ofMapP_isMap φ T).wf φ hφ hT

/-! ### Symmetry and group axioms -/

theorem anon (h : R'.Anon) : R.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G f hf ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h2
  exact ⟨hφ.injective h1, hφ.injective h2⟩

theorem igc (h : R'.IGC) : R.IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G i i' hi hi' ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h2
  exact ⟨hφ.injective h1, hφ.injective h2⟩

theorem fcs (h : R'.FCS) : R.FCS := by
  intro I O _ S ag T hT ε _ G p
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p)
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h1
  exact hφ.injective h1

theorem gsm (h : R'.GSM) : R.GSM := by
  intro I O _ S ag T hT ε _ G G' hG p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G G' hG ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h2
  exact ⟨hφ.le_iff_le.1 h1, hφ.le_iff_le.1 h2⟩

theorem gsa (h : R'.GSA) : R.GSA := by
  intro I O _ S ag T hT ε _ G G' p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G G' ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, ← map_add] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, ← map_add] at h2
  exact ⟨hφ.le_iff_le.1 h1, hφ.le_iff_le.1 h2⟩

theorem gpa (h : R'.GPA) : R.GPA := by
  intro I O _ S ag T hT ε _ G G' p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G G' ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, ← map_add] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, ← map_add] at h2
  exact ⟨hφ.le_iff_le.1 h1, hφ.le_iff_le.1 h2⟩

theorem ga (h : R'.GA) : R.GA := by
  intro I O _ S ag T hT ε _ G G' hd p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G G' hd ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, hc.rb hφ _ _ hT, ← map_add] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, hc.rf hφ _ _ hT, ← map_add] at h2
  exact ⟨hφ.injective h1, hφ.injective h2⟩

/-! ### Information-set and history axioms -/

theorem fiu (h : R'.FIU) : R.FIU := by
  intro I O _ S ag T hT ε _ i y p q hp hq hy
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε i y ((ofMapP φ T).transport p)
    ((ofMapP φ T).transport q) ((label_transport _ p).trans hp) ((label_transport _ q).trans hq) hy
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h1
  exact hφ.injective h1

theorem bil (h : R'.BIL) : R.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hd
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p)
    ((ofMapP φ T).transport q) ((isOutcome_transport _ p).trans hp) ((isOutcome_transport _ q).trans hq)
    (by rw [decPrefixes_transport, decPrefixes_transport, hd])
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  exact hφ.injective h1

/-! ### Safety and unavoidability -/

theorem nsr (h : R'.NSR) : R.NSR := by
  intro I O _ S ag T hT ε _ G hci σ hσ q hq hf
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε G
    (fun y hy => ((ofMapP φ T).countLabel_eq y).trans_le (hci y hy)) σ
    (fun q' hq' hf' => by
      obtain ⟨x, rfl⟩ := (ofMapP φ T).transport_surj q'
      rw [isOutcome_transport] at hq'
      rw [follows_transport] at hf'
      rw [inEvent_transport]
      exact hσ x hq' hf')
    ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq)
    ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at h1
  exact hφ.injective h1

theorem nur (h : R'.NUR) : R.NUR := by
  intro I O _ S ag T hT ε _ G
  obtain ⟨σ, hσ⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G
  refine ⟨σ, fun q hq hf => ?_⟩
  have h1 := hσ ((ofMapP φ T).transport q) ((isOutcome_transport _ q).trans hq)
    ((follows_transport _ _ _ _ q).trans hf)
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at h1
  exact hφ.injective h1

theorem nrv (h : R'.NRV) : R.NRV := by
  intro I O _ S ag T hT ε _ hu hcert q hq
  obtain ⟨G, hG, h1⟩ := h S ag (T.mapP φ) (wf hφ hT) ε ((ofMapP φ T).noUncertainty_eq.trans hu)
    ((certain_eq ε (ofMapP φ T)).trans hcert) ((ofMapP φ T).transport q)
    (((ofMapP φ T).inEvent_transport ε q).2 hq)
  refine ⟨G, hG, ?_⟩
  rw [hc.rb hφ _ _ hT, ← map_zero φ] at h1
  exact hφ.lt_iff_lt.1 h1

/-! ### Counterexamples lift -/

theorem not_anon (h : ¬ R.Anon) : ¬ R'.Anon := fun h' => h (hc.anon hφ h')
theorem not_igc (h : ¬ R.IGC) : ¬ R'.IGC := fun h' => h (hc.igc hφ h')
theorem not_fcs (h : ¬ R.FCS) : ¬ R'.FCS := fun h' => h (hc.fcs hφ h')
theorem not_gsm (h : ¬ R.GSM) : ¬ R'.GSM := fun h' => h (hc.gsm hφ h')
theorem not_gsa (h : ¬ R.GSA) : ¬ R'.GSA := fun h' => h (hc.gsa hφ h')
theorem not_gpa (h : ¬ R.GPA) : ¬ R'.GPA := fun h' => h (hc.gpa hφ h')
theorem not_ga (h : ¬ R.GA) : ¬ R'.GA := fun h' => h (hc.ga hφ h')
theorem not_fiu (h : ¬ R.FIU) : ¬ R'.FIU := fun h' => h (hc.fiu hφ h')
theorem not_bil (h : ¬ R.BIL) : ¬ R'.BIL := fun h' => h (hc.bil hφ h')
theorem not_nsr (h : ¬ R.NSR) : ¬ R'.NSR := fun h' => h (hc.nsr hφ h')
theorem not_nur (h : ¬ R.NUR) : ¬ R'.NUR := fun h' => h (hc.nur hφ h')
theorem not_nrv (h : ¬ R.NRV) : ¬ R'.NRV := fun h' => h (hc.nrv hφ h')

end RF.IsCast

end Responsibility

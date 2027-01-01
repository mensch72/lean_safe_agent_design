import Trial.AxiomPool.OthersPotentialDomainAudit
import Trial.AxiomPool.OthersRestrictedArena

/-!
# Audit: graph reachability is too large a certificate domain

The strongly connected arena from `OthersPotentialDomainAudit` has value `1`
from `false`, but no global Max lower certificate at that mean: the Min
self-loop at `true` would force `1 ≤ 0`.  The optimal Max strategy nevertheless
has the required history-independent guarantee, because every play following
it from `false` stays at `false`.  We formalize the certificate on that
singleton strategy-reachable domain and transport it back to the original
plays.
-/

namespace SafeAgents.Others.ReachableDomainAudit

open Filter
open scoped Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.PotentialDomainAudit
open SafeAgents.Others.RestrictedArena

/-- The states actually reachable when Max always chooses `false` from `false`. -/
def m9SCCDomain (s : Bool) : Prop := s = false

/-- The singleton domain is closed under at least one valid edge. -/
theorem m9SCCDomain_closed : ∀ s, m9SCCDomain s →
    ∃ a, m8SCCArena.valid s a ∧ m9SCCDomain (m8SCCArena.step s a) := by
  intro s hs
  change s = false at hs
  subst s
  refine ⟨false, ?_, ?_⟩
  · simp [m8SCCArena]
  · simp [m9SCCDomain, m8SCCArena]

/-- The arena restricted to the singleton strategy-reachable domain. -/
noncomputable def m9SCCRestricted : Arena {s // m9SCCDomain s} Bool :=
  m8RestrictArena m8SCCArena m9SCCDomain m9SCCDomain_closed

/-- The original optimal Max action, packaged as a totally valid strategy. -/
def m9SCCMaxStrategy : Strategy m8SCCArena where
  choose _ := false
  valid _ := by simp [m8SCCArena]

/-- The same action on the restricted arena. -/
noncomputable def m9SCCRestrictedMax : Strategy m9SCCRestricted where
  choose _ := false
  valid s := by
    rcases s with ⟨s, hs⟩
    change s = false at hs
    subst s
    simp [m9SCCRestricted, m8RestrictArena, m8SCCArena, m9SCCDomain]

/-- A global lower certificate at the value from `false` is impossible, even
without asking for a matching upper certificate. -/
theorem m9SCC_no_global_maxLowerCertificate_at_one {V : Bool → ℝ}
    {σ : Strategy m8SCCArena}
    (hσ : MaxLowerCertificate m8SCCArena 1 V σ) : False := by
  have h := hσ.2 true true m8SCCArena_owner_true (by simp [m8SCCArena])
  simp only [m8SCCArena] at h
  linarith

/-- In particular, the full strongly connected graph is not a valid domain for
a single lower certificate at `maxMinValue m8SCCArena false`. -/
theorem m9SCC_no_global_maxLowerCertificate_at_maxMinValue {V : Bool → ℝ}
    {σ : Strategy m8SCCArena}
    (hσ : MaxLowerCertificate m8SCCArena (maxMinValue m8SCCArena false) V σ) :
    False := by
  rw [m8SCC_maxMinValue_false] at hσ
  exact m9SCC_no_global_maxLowerCertificate_at_one hσ

/-- The singleton restricted arena has an explicit lower certificate at `1`. -/
theorem m9SCC_restricted_maxLowerCertificate :
    MaxLowerCertificate m9SCCRestricted 1 (fun _ => 0) m9SCCRestrictedMax := by
  constructor
  · intro s _hs
    rcases s with ⟨s, hs⟩
    change s = false at hs
    subst s
    norm_num [m9SCCRestrictedMax, m9SCCRestricted, m8RestrictArena,
      m8SCCArena, m9SCCDomain]
  · intro s a hs _ha
    rcases s with ⟨s, hsD⟩
    change s = false at hsD
    subst s
    simp [m9SCCRestricted, m8RestrictArena, m8SCCArena] at hs

/-- Every original play following the optimal Max strategy from `false` stays
in the singleton domain; Min never gets a move. -/
theorem m9SCC_state_eq_false (p : Play m8SCCArena false)
    (hp : FollowsMax m8SCCArena p m9SCCMaxStrategy) (n : ℕ) :
    p.state n = false := by
  induction n with
  | zero => exact p.state_zero
  | succ n ih =>
      have ho : m8SCCArena.owner (p.state n) = .max := by
        rw [ih]
        exact m8SCCArena_owner_false
      have ha := hp n ho
      have ha' : p.action n = false := by
        simpa [m9SCCMaxStrategy] using ha
      rw [p.state_succ n, ih, ha']
      rfl

/-- The restricted certificate gives the actual one-sided guarantee against
every history-dependent opposing play in this example. -/
theorem m9SCC_max_optimality_against_history (p : Play m8SCCArena false)
    (hp : FollowsMax m8SCCArena p m9SCCMaxStrategy) :
    (1 : ℝ) ≤ liminf (fun n => p.cesaro n) atTop := by
  let hpD : ∀ n, m9SCCDomain (p.state n) :=
    fun n => m9SCC_state_eq_false p hp n
  have hpR : m8FollowsMaxOn p hpD m9SCCRestrictedMax := by
    intro n ho
    have ha := hp n ho
    simpa [m9SCCMaxStrategy, m9SCCRestrictedMax] using ha
  have hcert : MaxLowerCertificate
      (m8RestrictArena m8SCCArena m9SCCDomain m9SCCDomain_closed)
      1 (fun _ => 0) m9SCCRestrictedMax := by
    simpa only [m9SCCRestricted] using m9SCC_restricted_maxLowerCertificate
  exact liminf_cesaro_ge_of_restricted_maxCertificate
    (G := m8SCCArena) (D := m9SCCDomain) (hD := m9SCCDomain_closed)
    (s := false) (by rfl) p hpD hcert hpR

end SafeAgents.Others.ReachableDomainAudit

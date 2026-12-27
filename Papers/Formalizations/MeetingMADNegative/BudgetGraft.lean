import Formalizations.MeetingMADNegative.BudgetCondition

/-!
# Actual grafting of budgeted rich subtrees

All children are genuine conditions. The common parent keeps its
original minimum-rich successor set exactly. Descendant trees of
different children cannot interfere because literal packet sequences
have incompatible first extensions.
-/
namespace Formalizations.MeetingMADNegative

open scoped ENNReal BigOperators

abbrev BTree (U : Ultrafilter ℕ) (E : Set (Set ℕ)) (k : Node → ℕ)
    (w : Node → ℝ≥0∞) := BudgetTree U E k w

theorem ValidPath.congr_desc {S S' : Node → Set Packet} {t : Node}
    (he : ∀ u, t <+: u → S u = S' u) (p : List Packet) :
    ValidPath S t p ↔ ValidPath S' t p := by
  induction p generalizing t with
  | nil => rfl
  | cons Q q ih =>
      have ht : t <+: t := ⟨[],by simp⟩
      have hc : t <+: child t Q := List.prefix_append _ _
      simp only [ValidPath,he t ht,ih (fun u hu => he u (hc.trans hu))]

theorem pathCost.congr_desc {c c' : Node → ℝ≥0∞} {t : Node}
    (he : ∀ u, t <+: u → c u = c' u) (p : List Packet) :
    pathCost c t p = pathCost c' t p := by
  induction p generalizing t with
  | nil => rfl
  | cons Q q ih =>
      have hp : t <+: t := ⟨[],by simp⟩
      have hc : t <+: child t Q := List.prefix_append _ _
      simp only [pathCost,he t hp,ih (fun u hu => he u (hc.trans hu))]

/-- Locate the actual next packet after the common stem. -/
def nextPacket (t u : Node) : Option Packet := (u.drop t.length).head?

theorem nextPacket_self (t : Node) : nextPacket t t = none := by
  simp [nextPacket]

theorem nextPacket_child {t u : Node} {Q : Packet}
    (hu : child t Q <+: u) : nextPacket t u = some Q := by
  obtain ⟨p,hp⟩ := hu
  subst u
  simp [nextPacket,child,List.append_assoc]

noncomputable def graftSucc {U E k w} {R : Set Packet}
    (t : Node) (C : R → BTree U E k w) : Node → Set Packet := by
  classical
  exact fun u => match nextPacket t u with
  | none => R
  | some Q => if h : Q ∈ R then (C ⟨Q,h⟩).succ u else ∅

noncomputable def graftMin {U E k w} {R : Set Packet}
    (t : Node) (r : ℕ) (C : R → BTree U E k w) : Node → ℕ := by
  classical
  exact fun u => match nextPacket t u with
  | none => r
  | some Q => if h : Q ∈ R then (C ⟨Q,h⟩).minBudget u else r

theorem graftSucc_self {U E k w} {R : Set Packet}
    (t : Node) (C : R → BTree U E k w) : graftSucc t C t = R := by
  simp [graftSucc,nextPacket_self]

theorem graftMin_self {U E k w} {R : Set Packet}
    (t : Node) (r : ℕ) (C : R → BTree U E k w) : graftMin t r C t = r := by
  simp [graftMin,nextPacket_self]

theorem graftSucc_child {U E k w} {R : Set Packet}
    {t u : Node} (C : R → BTree U E k w) (Q : R)
    (hu : child t Q.val <+: u) : graftSucc t C u = (C Q).succ u := by
  simp [graftSucc,nextPacket_child hu,Q.property]

theorem graftMin_child {U E k w} {R : Set Packet}
    {t u : Node} (r : ℕ) (C : R → BTree U E k w) (Q : R)
    (hu : child t Q.val <+: u) : graftMin t r C u = (C Q).minBudget u := by
  simp [graftMin,nextPacket_child hu,Q.property]

theorem graft_reach_cases {U E k w} {R : Set Packet} {t : Node}
    (C : R → BTree U E k w) (hst : ∀ Q : R, (C Q).stem = child t Q.val)
    {u : Node} (hu : Reach (graftSucc t C) t u) :
    u=t ∨ ∃ Q : R, Reach (C Q).succ (C Q).stem u := by
  induction hu with
  | root => exact Or.inl rfl
  | @next v P hv hP ih =>
      rcases ih with rfl | ⟨Q,hQ⟩
      · rw [graftSucc_self] at hP
        exact Or.inr ⟨⟨P,hP⟩,hst ⟨P,hP⟩ ▸ Reach.root⟩
      · have hprefix : child t Q.val <+: v := by
          obtain ⟨p,hp,_⟩ := hQ.path
          rw [hp,hst Q]
          exact List.prefix_append _ _
        rw [graftSucc_child C Q hprefix] at hP
        exact Or.inr ⟨Q,Reach.next hQ hP⟩

theorem branchPrefix_head (b : ℕ → Packet) (n : ℕ) :
    branchPrefix b (n+1) = b 0 :: branchPrefix (fun i => b (i+1)) n := by
  exact List.ofFn_succ

theorem graft_branch_tail {U E k w} {R : Set Packet} {t : Node}
    (C : R → BTree U E k w) (hst : ∀ Q : R, (C Q).stem = child t Q.val)
    {b : ℕ → Packet} (hb : IsPacketBranch (graftSucc t C) t b) :
    ∃ h : b 0 ∈ R, IsPacketBranch (C ⟨b 0,h⟩).succ (C ⟨b 0,h⟩).stem
      (fun n => b (n+1)) := by
  have h0 := hb 1
  rw [branchPrefix_head] at h0
  have h : b 0 ∈ R := by
    have hh := h0.1
    rwa [graftSucc_self] at hh
  let Q : R := ⟨b 0,h⟩
  refine ⟨h,?_⟩
  intro n
  have hv := hb (n+1)
  rw [branchPrefix_head] at hv
  have hdest : ∀ u, child t (b 0) <+: u →
      graftSucc t C u = (C Q).succ u := fun u hu => graftSucc_child C Q hu
  have htail := (ValidPath.congr_desc hdest _).mp hv.2
  exact (hst Q).symm ▸ htail

/-- Rooted graft of an actual infinite rich set of child conditions. -/
noncomputable def BudgetTree.graft {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (t : Node) (r : ℕ) (R : Set Packet)
    (hr : MinRichAt U E (k t) r R)
    (hRarity : ∀ Q ∈ R, Q.card = k t)
    (wf : w t < ⊤)
    (C : R → BudgetTree U E k w) (hst : ∀ Q : R, (C Q).stem = child t Q.val) :
    BudgetTree U E k w where
  stem := t
  succ := graftSucc t C
  minBudget := graftMin t r C
  arity u hu P hP := by
    rcases graft_reach_cases C hst hu with rfl | ⟨Q,hQ⟩
    · rw [graftSucc_self] at hP
      exact hRarity P hP
    · have hprefix : child t Q.val <+: u := by
        obtain ⟨p,hp,_⟩ := hQ.path
        rw [hp,hst Q]
        exact List.prefix_append _ _
      rw [graftSucc_child C Q hprefix] at hP
      exact (C Q).arity u hQ P hP
  localRich u hu := by
    rcases graft_reach_cases C hst hu with rfl | ⟨Q,hQ⟩
    · rw [graftSucc_self,graftMin_self]
      exact hr
    · have hprefix : child t Q.val <+: u := by
        obtain ⟨p,hp,_⟩ := hQ.path
        rw [hp,hst Q]
        exact List.prefix_append _ _
      rw [graftSucc_child C Q hprefix,graftMin_child r C Q hprefix]
      exact (C Q).localRich u hQ
  branchFinite b hb := by
    obtain ⟨h,hb'⟩ := graft_branch_tail C hst hb
    let Q : R := ⟨b 0,h⟩
    let c : Node → ℝ≥0∞ := fun u => (graftMin t r C u : ℝ≥0∞)*w u
    have h0 : c t = (r : ℝ≥0∞)*w t := by simp [c,graftMin_self]
    have htail : ∀ u, child t Q.val <+: u → c u = (C Q).cost u := by
      intro u hu
      exact congrArg (fun z : ℕ => (z : ℝ≥0∞)*w u) (graftMin_child r C Q hu)
    have hh : ∀ n, pathCost c t (branchPrefix b n) ≤
        c t + branchCost (C Q).cost (C Q).stem (fun i => b (i+1)) := by
      intro n
      cases n with
      | zero => simp [pathCost]
      | succ n =>
          rw [branchPrefix_head,pathCost,pathCost.congr_desc htail,← hst Q]
          exact add_le_add le_rfl (finite_path_cost_le (C Q).cost (C Q).stem _ n)
    change branchCost c t b < ⊤
    have hle : branchCost c t b ≤ c t + branchCost (C Q).cost (C Q).stem
        (fun i => b (i+1)) := by
      unfold branchCost
      rw [ENNReal.tsum_eq_iSup_nat]
      apply iSup_le
      intro n
      rw [← pathCost_prefix]
      exact hh n
    exact hle.trans_lt (ENNReal.add_lt_top.mpr
      ⟨by rw [h0]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top r) wf,
        (C Q).branchFinite _ hb'⟩)

/-- A graft of stronger child conditions is itself stronger than the
original tree. -/
theorem BudgetTree.graft_stronger {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (t : Node) (ht : Reach T.succ T.stem t)
    (r : ℕ) (R : Set Packet) (hr : MinRichAt U E (k t) r R)
    (hRarity : ∀ Q ∈ R, Q.card = k t)
    (wf : w t < ⊤) (hR : R ⊆ T.succ t)
    (C : R → BudgetTree U E k w) (hst : ∀ Q : R, (C Q).stem = child t Q.val)
    (hC : ∀ Q, (C Q).Stronger T) :
    (BudgetTree.graft t r R hr (fun Q hQ => T.arity t ht Q (hR hQ)) wf C hst).Stronger T := by
  refine ⟨ht,?_⟩
  intro u hu
  change graftSucc t C u ⊆ T.succ u
  rcases graft_reach_cases C hst hu with rfl | ⟨Q,hQ⟩
  · rwa [graftSucc_self]
  · have hprefix : child t Q.val <+: u := by
      obtain ⟨p,hp,_⟩ := hQ.path
      rw [hp,hst Q]
      exact List.prefix_append _ _
    rw [graftSucc_child C Q hprefix]
    exact (hC Q).2 u hQ

#print axioms BudgetTree.graft
#print axioms BudgetTree.graft_stronger

end Formalizations.MeetingMADNegative



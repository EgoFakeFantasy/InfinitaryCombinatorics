import Formalizations.MeetingMADNegativeInner.NativeDyadic
import Formalizations.MeetingMADNegativeInner.RichRow
import Formalizations.MeetingMADNegativeInner.NativePrune

/-! Literal finite packet trees and their native branch charges.
The valid full tree is cut out of the full finite-sequence space. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketAlphabet_d / packetAlphabet_m (w D) in M using I :=
  ⟪∀ Q, Q ∈ D ↔ Q ⊆ w ∧ finite_sat_l(w,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketValidWord_d / packetValidWord_m (w K D s) in M using I :=
  ⟪(∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(s,n,D)) ∧
    ∀ i Q, entry_sat_l(i,Q,s) →
      ∃ k, entry_sat_l(i,k,K) ∧ Formula.satisfies_equinumerous_iff(k,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketSuccRow_d / packetSuccRow_m (w D T s R) in M using I :=
  ⟪∀ Q, Q ∈ R ↔ Q ∈ D ∧ ∃ t ∈ T, fseq_end_sat_l(w,t,s,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRank_d / packetRank_m (w A U K D T s r) in M using I :=
  ⟪∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(s,n,D) ∧
    ∃ k, entry_sat_l(n,k,K) ∧ ∃ R, packetSuccRow_sat_l(w,D,T,s,R) ∧
      packetRow_sat_l(w,k,R) ∧ minRich_sat_l(w,A,U,k,r,R)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketBranch_d / packetBranch_m (w D T g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,w,D) ∧
    ∀ n ∈ w, ∃ s ∈ T, Formula.satisfies_isRestriction_iff(s,g,n)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketBranchBudget_d / packetBranchBudget_m (w A U K D T t) in M using I :=
  ⟪∀ g, packetBranch_sat_l(w,D,T,g) → ∃ f, dyadicBudget_sat_l(w,f) ∧
    ∀ n ∈ w, ∀ s ∈ T, Formula.satisfies_isRestriction_iff(s,g,n) → t ⊆ s →
      ∀ r, entry_sat_l(n,r,f) → packetRank_sat_l(w,A,U,K,D,T,s,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BudgetTree_d / budgetTree_m (w A U K D S T t) in M using I :=
  ⟪tree_sat_l(S,T) ∧ t ∈ T ∧
    (∀ s ∈ T, packetValidWord_sat_l(w,K,D,s) ∧ (s ⊆ t ∨ t ⊆ s)) ∧
    (∀ s ∈ T, t ⊆ s → ∃ r, packetRank_sat_l(w,A,U,K,D,T,s,r)) ∧
    packetBranchBudget_sat_l(w,A,U,K,D,T,t)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate WeightedCondition_d / weightedCondition_m (w A U K D S T) in M using I :=
  ⟪∃ t, budgetTree_sat_l(w,A,U,K,D,S,T,t)⟫

/- The fixed full valid-word tree. The carrier S is the entire
finite-sequence space on the finite packet alphabet. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketFullTree_d / packetFullTree_m (w K D S T) in M using I :=
  ⟪∀ s, s ∈ T ↔ s ∈ S ∧ packetValidWord_sat_l(w,K,D,s)⟫

variable {w A U K D S T T' t t' s r R R' : M.Domain}

theoremₛ packet_alphabet_exists (_hw : M.IsOmega w) :
    ∃ D, PacketAlphabet_d pairs w D := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf w
  obtainₛ D,read := ⟪Q ∈ P | finite_sat_l(w,Q)⟫ using pairs
  exact ⟨D,fun Q => (read Q).trans (and_congr (power Q) Iff.rfl)⟩

theoremₛ packet_succ_row_exists (w D T s : M.Domain) :
    ∃ R, PacketSuccRow_d pairs w D T s R := by
  obtainₛ R,read := ⟪Q ∈ D | ∃ u ∈ T, fseq_end_sat_l(w,u,s,Q)⟫ using pairs
  exact ⟨R,read⟩

theorem packet_succ_row_unique (h : PacketSuccRow_d pairs w D T s R)
    (h' : PacketSuccRow_d pairs w D T s R') : R = R' :=
  Z.1.eq_of_same_members _ _ (fun Q => (h Q).trans (h' Q).symm)

theorem packet_rank_unique (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo pairs K w w)
    {r'} (h : PacketRank_d pairs w A U K D T s r)
    (h' : PacketRank_d pairs w A U K D T s r') : r = r' := by
  obtain_dep ⟨n,hn,fs,k,nk,R,rr,_,m⟩ := h
  obtain_dep ⟨n',hn',fs',k',nk',R',rr',_,m'⟩ := h'
  have e : n = n' := Z.1.eq_of_same_members _ _ (fun i => (fs.2.1 i).trans (fs'.2.1 i).symm)
  subst n'
  have e := fn.1.2 n k k' nk nk'
  subst k'
  have e := packet_succ_row_unique Z rr rr'
  subst R'
  exact minRich_unique Z hw m m'

/-- Same- or later-trunk literal thinning with unchanged actual
successor ranks preserves every old budget witness, including in
nonstandard models. Values before the trunk are immaterial. -/
theorem packetBudget_mono_same_rank
    (old : PacketBranchBudget_d pairs w A U K D T t)
    (sub : M.MemberSubset T' T) (tt : M.MemberSubset t t')
    (rank : ∀ s, M.mem s T' → M.MemberSubset t' s →
      ∀ r, PacketRank_d pairs w A U K D T s r → PacketRank_d pairs w A U K D T' s r) :
    PacketBranchBudget_d pairs w A U K D T' t' := by
  intro g hg
  have hg' : PacketBranch_d pairs w D T g := ⟨hg.1,fun n hn => by
    obtain_dep ⟨s,hs,rest⟩ := hg.2 n hn
    exact ⟨s,sub s hs,rest⟩⟩
  obtain_dep ⟨f,budget,law⟩ := old g hg'
  refine ⟨f,budget,?_⟩
  intro n hn s hs rest ts r nr
  exact rank s hs ts r (law n hn s (sub s hs) rest (fun x hx => ts x (tt x hx)) r nr)

end Formalizations.MeetingMADNegativeInner
import Formalizations.MeetingMADNegativeInner.NativeLevelFront
import Formalizations.MeetingMADNegativeInner.NativeDyadicSplice

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w A U K D S T B s j : M.Domain}

theoremₛ native_splice_budget (hw : M.IsOmega w) :
    SpliceBudget_d Z w j := by
  intro f g fb gb
  obtain_dep ⟨h,hb,read⟩ := budget_splice Z (j := j) hw fb gb
  refine ⟨h,hb,?_,?_⟩
  · intro i r ij
    refine ⟨fun ir => ?_,fun ir => (read i r).mpr ⟨fb.1.input_mem_of_pairMember ir,Or.inl ⟨ij,ir⟩⟩⟩
    exact ((read i r).mp ir).2.elim And.right (fun no => (no.1 ij).elim)
  · intro i r ij
    refine ⟨fun ir => ?_,fun ir => (read i r).mpr ⟨gb.1.input_mem_of_pairMember ir,Or.inr ⟨ij,ir⟩⟩⟩
    exact ((read i r).mp ir).2.elim (fun yes => (ij yes.1).elim) And.right

/-- A simultaneous internal finite-level front refinement. Its only
density premise is the actual stop-set condition, not a fusion or
front-existence assumption. -/
theoremₛ native_level_dense_front
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (dense : ∀ Q t, BudgetTree_d pairs w A U K D S Q t → M.MemberSubset Q T →
      ∃ Y v, M.mem Y B ∧ BudgetTree_d pairs w A U K D S Y v ∧
        M.MemberSubset Y Q ∧ M.MemberSubset t v) :
    ∃ Q, PacketLevelFront_d pairs w A U K D S T B s j Q := by
  apply native_level_front Z hw space free tree hj slen (native_splice_budget Z hw)
  intro y yt sy fy
  obtain_dep ⟨T₀,b₀,sub,law⟩ := packet_cone_above Z hw space tree yt sy
  have rank x (xt : M.mem x T₀) (yx : M.MemberSubset y x) :
      ∀ r, PacketRank_d pairs w A U K D T x r →
        PacketRank_d pairs w A U K D T₀ x r := by
    intro r old
    apply packet_rank_of_desc_equal Z _ old
    intro v xv
    exact ⟨fun vt => (law v).mpr ⟨vt,Or.inr (fun p hp => xv p (yx p hp))⟩,sub v⟩
  obtain_dep ⟨Q,fr⟩ := native_front_dense Z hw space b₀ fnK free ram
    (fun i r hi hr => native_replace_budget Z hw hi hr) (B := B) (by
      intro Q bQ Q₀
      exact dense Q y bQ (fun p hp => sub p (Q₀ p hp)))
  exact ⟨Q,native_front_base Z sub rank fr⟩

#print axioms native_splice_budget
#print axioms native_level_dense_front
end Formalizations.MeetingMADNegativeInner

import Formalizations.MeetingMADNegativeInner.NativeAllReads
import Formalizations.MeetingMADNegativeInner.NativeVectorFront

/-! Actual all-node finite-prefix read fusion, with the finite vector
source discharged by the genuine internally finite homogeneous front. -/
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
variable {w A U K D S C R top H e s p a : M.Domain}

theoremₛ native_all_node_reads_actual
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs w a)
    (addresses : M.IsSetFunctionFromTo pairs e S w)
    (pc : M.mem p C)
    (tree : BudgetTree_d pairs w A U K D S p s) :
    ∃ Q, M.mem Q C ∧ BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q p ∧
      AllNodeReads_d M w C R H Q s e := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  exact native_all_node_reads Z hw space free fnK pos tab valid fa addresses
    (E := o)
    (fun T s j d B tree hj hd stop => native_vector_front Z hw space fnK free ram
      pos tab valid fa tree hj hd stop) pc tree

#print axioms native_all_node_reads_actual
end Formalizations.MeetingMADNegativeInner

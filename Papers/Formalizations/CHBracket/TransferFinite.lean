import Formalizations.CHBracket.MixedQuotient

/-!
# Finite assignment tables in the ultrapowers

Any internally finite graph with inputs and outputs in one of the
transitive models is itself in the model. This applies even when the
graph was selected outside that model using a Boolean homomorphism.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
open Palette

namespace TransitiveModel
variable (M : TransitiveModel S)

variable {N Y F E X : S.Domain}

theorem pair_mem {x y p} (i : S.mem x M.U) (j : S.mem y M.U)
    (k : KPair_d S p x y) : S.mem p M.U := by
  let a : M.X.Domain := ⟨x,i⟩
  let b : M.X.Domain := ⟨y,j⟩
  obtain ⟨u,h⟩ := (kp_pair_l (ZFCMinus.models_kp_l M.theory)).total a b
  have e : p = u.val := kpair_unique_l _ M.z.1 k (image_kpair_l M.val M.full h)
  exact e.symm ▸ u.property

theorem finite_relation (hw : S.IsOmega w)
    (x : Finite_d (pairing M.z) w X) (y : Finite_d (pairing M.z) w Y)
    (i : S.MemberSubset X M.U) (j : S.MemberSubset Y M.U)
    (t : ∀ p, S.mem p E → ∃ a, S.mem a X ∧ ∃ b, S.mem b Y ∧ KPair_d S p a b) :
    S.mem E M.U := by
  have z := ZFC.models_zf_l M.z
  obtain ⟨P,g⟩ := KP.kprod_exists_l (ZF.modelsKP z) X Y
  have d := ZF.finite_product_l (pairing M.z) z hw x y g
  apply M.finite hw (ZF.finite_subset_l (pairing M.z) z d (fun p m => (g p).mpr (t _ m)))
  intro p m
  obtain ⟨a,h,b,k,e⟩ := t p m
  exact M.pair_mem (i _ h) (j _ k) e

theorem finite_graph (hw : S.IsOmega w) (fin : Finite_d (pairing M.z) w N)
    (i : S.MemberSubset N M.U) (h : Fn0_d N Y F)
    (k : ∀ a b, Rd_entry_d a b F → S.mem b M.U) : S.mem F M.U := by
  have z := ZFC.models_zf_l M.z
  let I := pairing M.z
  have fn := fn0_function_l (ZF.modelsKP z) h
  obtain ⟨A,t⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  have l : S.IsSetFunctionFromTo I F N A := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro a m
    obtain ⟨b,_,e⟩ := fn.2.2 a m
    exact ⟨b,(t b).mpr ⟨a,e⟩,e⟩
  have f := ZF.finite_image_l I z hw fin l (by
    intro b m
    obtain ⟨a,e⟩ := (t b).mp m
    exact ⟨a,(h.bound_l e).1,e⟩)
  refine M.finite_relation hw fin f i (fun _ m => k _ _ ((t _).mp m).choose_spec) ?_
  intro p m
  obtain ⟨a,u,b,_,e⟩ := h.1 p m
  exact ⟨a,u,b,(t b).mpr ⟨a,_,e,m⟩,e⟩

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

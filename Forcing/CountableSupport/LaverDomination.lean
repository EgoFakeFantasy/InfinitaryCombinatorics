import LaverFast

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S

/-- One branch is strictly eventually above every old function. -/
theoremₛ dominates {N : Structure.{u}} (Z' : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : order) (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H)) :
    let I := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → Strict_d N (j ω) (j f) g := by
  intro I
  obtain_dep ⟨B,R,m⟩ := auxiliary Z hw pos
  obtain_dep ⟨g,fn,law⟩ := possible_branch Z Z' j inj full sub gen
    (fun _ hi => decisions Z hw pos m gen hi)
    (fun _ hp => levels Z hw m (forget Z hw pos m hp))
    (fun r p rp => ((pos.2.2.2 r p).mp rp).2.2)
  refine ⟨g,fn,?_⟩
  intro f hf
  obtain_dep ⟨p,hp,n,hn,fast⟩ := fast_dense Z hw pos m gen hf
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  refine ⟨j n,mem.mpr hn,?_⟩
  intro a ha na x y ax ay
  obtain ⟨i,hi,rfl⟩ := (full ω a).mp ha
  obtain_dep ⟨b,_,ib⟩ := hf.2.2 i hi
  obtain ⟨c,_,rfl⟩ := (full ω y).mp (fn.output_mem_of_pairMember ay)
  obtain_dep ⟨u,hu,iu⟩ := law _ _ ay _ hp
  obtain ⟨t,ht,rfl⟩ := (full p u).mp hu
  have mapped : N.IsSetFunctionFromTo I (j f) (j ω) (j ω) := image_function_l j inj full hf
  have eq := mapped.1.2 _ _ _ ax ((edge _ _ _).mp ib)
  subst x
  exact mem.mpr (fast t ht i hi (mem.mp na) b c ib ((edge _ _ _).mpr iu))

end Laver
end InfinitaryCombinatorics.CountableSupport

import SlalomTests

/-! Size of a family of slaloms and a canonical positive divergent width. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

/-- The same estimate applies to arbitrary typed relations and to the
more restricted stock for each width. -/
theoremₛ relation_size (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (ty : ∀ s, M.mem s A → Typed_d M w s) :
    M.CardinalLessOrEqual pairs A c := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ e => e)
  obtain_dep ⟨f,hf⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pq power hf
  have incl : M.MemberSubset A Q := fun s hs => (pq s).mpr (typed_sub Z prod (ty s hs))
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs incl
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hi hg
  obtain_dep ⟨l,hl⟩ := cont.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs hj hl.1

theoremₛ successor_width (hw : M.IsOmega w) :
    ∃ h, Budget_d pairs w h ∧ ∀ i k, Entry_d M i k h → M.SuccessorOf k i := by
  obtainₛ h,fn,law := ⟪i ∈ w ↦ k ∈ w | Formula.satisfies_isSuccessor_iff(k,i)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨k,sk,_⟩ := hw.1.2 i hi
    exact ⟨k,sk⟩
  case unique => exact fun _ _ _ _ a b => a.eq Z.1 b
  case bound =>
    intro i k hi sk
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
    exact sj.eq Z.1 sk ▸ hj
  have step i k ik := ((law i k).mp ik).2
  refine ⟨h,⟨⟨fn,fun i k ik => ⟨i,(step i k ik).predecessor_mem⟩⟩,?_⟩,step⟩
  intro m hm
  refine ⟨m,hm,?_⟩
  intro i hi ge
  obtain_dep ⟨k,hk,ik⟩ := fn.2.2 i hi
  refine ⟨k,hk,ik,(step i k ik m).mpr ?_⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare m hm i hi with eq | lt | gt
  · exact .inr eq
  · exact .inl lt
  exact (ge gt).elim

end Narrow

end InfinitaryCombinatorics.CountableSupport

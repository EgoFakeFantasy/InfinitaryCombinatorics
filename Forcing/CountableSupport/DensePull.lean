import DenseCone

/-! Pull dense open sets below an arbitrary infinite condition back to the full order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Cone
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q : M.Domain}

variable (M : Structure.{u}) in
set_predicate Pull_d / pull_m (f D Y) in M :=
  ⟪∃ V ∈ D, ∀ i ∈ Y, ∀ y, entry_sat_l(i,y,f) → y ∈ V⟫

/-- Every infinite set of indices has a literal infinite subset
whose image is inside a member of the dense set. -/
theoremₛ pull_dense (hw : M.IsOmega w) (seq : Listing pairs w B f)
    (dense : Sp_dense_d pairs w D) (inf : InfiniteReal_d M w X) :
    ∃ Y, InfiniteReal_d M w Y ∧ M.MemberSubset Y X ∧ Pull_d M f D Y := by
  obtain_dep ⟨U,_,big,image⟩ := infinite_image Z hw seq inf
  obtain_dep ⟨V,hv,vu⟩ := dense.2.1 U big
  have vinf := (infinite Z hw).mp (dense.1 V hv)
  obtain_dep ⟨n,hn,tail⟩ := (fe_subset_tail_l pairs zf hw vinf.1).mp vu
  obtainₛ Y,mem := ⟪i ∈ X | ∃ y ∈ V, entry_sat_l(i,y,f)⟫
  have sub : M.MemberSubset Y X := fun i hi => ((mem i).mp hi).1
  have fn := seq.2.1.1.1
  refine ⟨Y,⟨fun i hi => inf.1 i (sub i hi),?_⟩,sub,V,hv,?_⟩
  · intro i hi
    obtain_dep ⟨a,ha,ia⟩ := fn.2.2 i hi
    obtain_dep ⟨b,hb,ab,nb⟩ := above_two Z hw (seq.1.1 a ha) hn
    obtain_dep ⟨y,hy,by'⟩ := vinf.2 b hb
    have yo := (hw.isOrdinal kp).mem (vinf.1 y hy)
    have yu := tail y hy (fun yn => KP.mem_irrefl_d kp y
      (yo.transitive n (yo.transitive b by' n nb) y yn))
    obtain_dep ⟨j,hj,jy⟩ := (image y).mp yu
    exact ⟨j,(mem j).mpr ⟨hj,y,hy,jy⟩,before Z hw seq ia jy (yo.transitive b by' a ab)⟩
  intro i hi y iy
  obtain_dep ⟨_,t,ht,it⟩ := (mem i).mp hi
  exact fn.1.2 i t y it iy ▸ ht

/-- Almost inclusion into a reservoir is enough after transporting
the generic real to B. Downward openness is used only here. -/
theoremₛ lift_meet (hw : M.IsOmega w) (seq : Listing pairs w B f)
    (dense : Sp_dense_d pairs w D) (big : Sp_inf_d pairs w Y)
    (image : Range_d M f X Y) (tail : Mathias.Almost M w X A)
    (pool : Pull_d M f D A) : M.mem Y D := by
  obtain_dep ⟨V,hv,into⟩ := pool
  obtain_dep ⟨n,hn,past⟩ := tail
  obtain_dep ⟨a,ha,na⟩ := seq.2.1.1.1.2.2 n hn
  obtain_dep ⟨t,succ,ht⟩ := hw.1.2 a (seq.1.1 a ha)
  apply dense.2.2 V hv Y big
  refine (fe_subset_tail_l pairs zf hw big.1).mpr ⟨t,ht,?_⟩
  intro y hy out
  obtain_dep ⟨i,hi,iy⟩ := (image y).mp hy
  have ay : M.mem a y := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare y (big.1 y hy) a (seq.1.1 a ha) with eq | lt | gt
    · exact (out ((succ y).mpr (.inr eq))).elim
    · exact (out ((succ y).mpr (.inl lt))).elim
    exact gt
  exact into i (past i hi (before Z hw seq na iy ay)) y iy

end Characteristics.Cone
end InfinitaryCombinatorics.CountableSupport

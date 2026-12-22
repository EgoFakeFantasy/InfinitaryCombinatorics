import Formalizations.UniversalNull.MeanIndicator
import Formalizations.UniversalNull.SlicePartition

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (pf : Profile_d pairs w J f)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include pf in
theoremₛ strip_constant (n k : Mesh Z hw) (dj : M.MemberSubset D J) (fd : fin D)
    (constant : ∀ j, ∀ h : M.mem j D, term Z pf n (dj _ h) = k) :
    Average.total Z pf n dj fd = size Z hw fd * k := by
  obtain_dep ⟨Y,strip,sz⟩ := total_spec Z pf n dj fd
  apply Eq.symm
  refine mul_eq ⟨D,k.val,Y,size_spec fd,k.self,?_,sz⟩
  intro u
  rw [strip_read Z pf n dj strip u]
  constructor
  · rintro ⟨j,hj,i,hi,key⟩
    exact ⟨j,hj,i,(constant j hj) ▸ hi,key⟩
  rintro ⟨j,hj,i,hi,key⟩
  exact ⟨j,hj,i,(constant j hj).symm ▸ hi,key⟩

include pf in
theoremₛ strip_union (n : Mesh Z hw)
    (xj : M.MemberSubset X J) (yj : M.MemberSubset Y J) (wj : M.MemberSubset W J)
    (fx : fin X) (fy : fin Y) (fw : fin W) (dis : M.IsDisjoint X Y) (un : M.IsUnionOfTwo W X Y) :
    Average.total Z pf n wj fw = Average.total Z pf n xj fx + Average.total Z pf n yj fy := by
  obtain_dep ⟨P₀,sx,hx⟩ := total_spec Z pf n xj fx
  obtain_dep ⟨Q₀,sy,hy⟩ := total_spec Z pf n yj fy
  obtain_dep ⟨R₀,sw,hh⟩ := total_spec Z pf n wj fw
  apply Eq.symm
  refine sum_eq ⟨P₀,Q₀,R₀,hx,hy,?_,?_,hh⟩
  · rintro u ⟨up,uq⟩
    obtain_dep ⟨j,hj,_,_,_,_,_,_,key⟩ := (sx _).mp up
    obtain_dep ⟨i,hi,_,_,_,_,_,_,key'⟩ := (sy _).mp uq
    exact dis j ⟨hj,(kpair_injective_l M key key').1.symm ▸ hi⟩
  intro u
  rw [sw u,sx u,sy u]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ((un j).mp hj).elim (fun m => .inl ⟨j,m,h⟩) (fun m => .inr ⟨j,m,h⟩)
  rintro (⟨j,hj,h⟩|⟨j,hj,h⟩)
  · exact ⟨j,(un j).mpr (.inl hj),h⟩
  exact ⟨j,(un j).mpr (.inr hj),h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.GridStrip

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)

theoremₛ grid_empty (empty : ∀ i, ¬ M.mem i E) :
    gridTotal Z p n ei dj fe fd = 0 := by
  apply Mesh.ext
  refine grid_total_eq Z p n ei dj fe fd ⟨_,?_,Mesh.self (0 : Mesh Z hw)⟩
  exact fun u => ⟨fun h => (Mesh.empty u h).elim,fun ⟨i,h,_⟩ => (empty i h).elim⟩

theoremₛ grid_insert (si : M.MemberSubset S I) (hi : M.mem i I) (fs : fin S)
    (ins : ∀ x, M.mem x S ↔ M.mem x E ∨ x = i) (fresh : ¬ M.mem i E) :
    gridTotal Z p n si dj fs fd = gridTotal Z p n ei dj fe fd +
      total Z (row_profile Z p hi) n dj fd := by
  obtain_dep ⟨X,a,hx⟩ := grid_total_spec Z p n ei dj fe fd
  obtain_dep ⟨Y,b,hy⟩ := grid_total_spec Z p n si dj fs fd
  obtain_dep ⟨U,c,hu⟩ := total_spec Z (row_profile Z p hi) n dj fd
  obtain_dep ⟨V,row⟩ := ZF.exists_cartesianRow zf pairs i U
  apply Eq.symm
  refine sum_eq ⟨X,V,Y,hx,⟨hu.1,hu.2.trans zf pairs (ZF.equinumerous_cartesianRow zf pairs row)⟩,?_,?_,hy⟩
  · rintro u ⟨ux,uv⟩
    obtain_dep ⟨j,hj,_,_,_,_,_,_,key⟩ := (a u).mp ux
    obtain_dep ⟨_,_,key'⟩ := (row u).mp uv
    exact fresh ((kpair_injective_l M key key').1 ▸ hj)
  intro u
  rw [b u,a u,row u]
  constructor
  · rintro ⟨j,hj,f,W,jf,strip,t,tw,key⟩
    rcases (ins j).mp hj with h | hj'
    · exact .inl ⟨j,h,f,W,jf,strip,t,tw,key⟩
    subst j
    have eq := (p i hi).choose_spec.2.2 _ jf
    subst f
    exact .inr ⟨t,(c t).mpr ((strip t).mp tw),key⟩
  rintro (⟨j,h,f,W,jf,strip,t,tw,key⟩|⟨t,h,key⟩)
  · exact ⟨j,(ins j).mpr (.inl h),f,W,jf,strip,t,tw,key⟩
  exact ⟨i,(ins i).mpr (.inr rfl),_,U,row_entry Z p hi,c,t,h,key⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

import Formalizations.UniversalNull.PrefixLabels

/-! The piecewise prefix permutations are a group on the set of labelled
points with the equality order. This lets us reuse the library's group-image theorem. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

include hw py cart fam in
theoremₛ spatial_group : ∃ R, AutGroup_d M X R F := by
  obtain_dep ⟨R,_,id⟩ := aut_id_l zf X X X
  refine ⟨R,?_,?_,?_,?_⟩
  · intro f hf
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
    refine aut_of_bij_l Z.1 (KP.exists_pair kp) fp.1 ?_ ?_
    · intro x y a b xa yb
      rw [id _ _,id _ _,and_iff_right (fp.1.1.1.input_mem_of_pairMember xa),
        and_iff_right (fp.1.1.1.output_mem_of_pairMember xa)]
      exact ⟨fun eq => fp.1.1.1.1.2 _ _ _ yb (eq.symm ▸ xa),
        fun eq => fp.1.1.2 _ _ _ yb (eq.symm ▸ xa)⟩
    intro x y xy
    exact iff_of_false (proper Z (fp.1.1.1.input_mem_of_pairMember xy))
      (proper Z (fp.1.1.1.output_mem_of_pairMember xy))
  · obtain_dep ⟨n,hn,f,fp,unit⟩ := identity_pieces Z hw P X
    refine ⟨f,(fam _).mpr ⟨n,hn,fp⟩,?_⟩
    intro r hr
    obtain_dep ⟨k,hk,x,hx,rx⟩ := (cart _).mp hr
    obtain_dep ⟨l,_,y,_,xy⟩ := point_at Z cart fp hk hx
    obtain ⟨rfl,rfl⟩ := unit _ _ _ _ xy
    exact (point_entry Z rx rx).mp xy
  · intro f hf
    obtain_dep ⟨n,hn,fp⟩ := (fam _).mp hf
    obtain_dep ⟨g,gp,rev⟩ := reverse_pieces Z fp
    refine ⟨g,(fam _).mpr ⟨n,hn,gp⟩,?_⟩
    intro r s
    constructor
    · intro rs
      obtain_dep ⟨k,_,x,_,rx⟩ := (cart _).mp (gp.1.1.1.input_mem_of_pairMember rs)
      obtain_dep ⟨l,_,y,_,sy⟩ := (cart _).mp (gp.1.1.1.output_mem_of_pairMember rs)
      exact (point_entry Z sy rx).mp ((rev _ _ _ _).mp ((point_entry Z rx sy).mpr rs))
    intro sr
    obtain_dep ⟨k,_,x,_,rx⟩ := (cart _).mp (fp.1.1.1.output_mem_of_pairMember sr)
    obtain_dep ⟨l,_,y,_,sy⟩ := (cart _).mp (fp.1.1.1.input_mem_of_pairMember sr)
    exact (point_entry Z rx sy).mp ((rev _ _ _ _).mpr ((point_entry Z sy rx).mpr sr))
  intro f hf g hg
  obtain_dep ⟨n,hn,fp⟩ := (fam _).mp hf
  obtain_dep ⟨m,hm,gp⟩ := (fam _).mp hg
  obtain_dep ⟨j,hj,h,hp,comp⟩ := compose_pieces Z hw py cart hn hm fp gp
  exact ⟨h,(fam _).mpr ⟨j,hj,hp⟩,composite_of_points Z cart fp.1.1.1 gp.1.1.1 hp.1.1.1 comp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

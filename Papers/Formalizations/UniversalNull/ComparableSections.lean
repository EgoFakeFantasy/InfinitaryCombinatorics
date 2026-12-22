import Formalizations.UniversalNull.SectionPair
import Formalizations.UniversalNull.GenericBoolean

/-! Two regular sections pointwise ordered in a complete Boolean algebra agree, since one projected generic cannot properly contain the other. -/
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
open Forest Insertion BooleanZF Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (od : Cond_order_d M D V D) (alg : Cba_d pairs A R z)
    (pos : PositivePart_d M A R z C S)
    (left : ProjectSection_d pairs C S D V f F)
    (right : ProjectSection_d pairs C S D V g G)

include onto od alg pos left right in
theoremₛ comparable_sections (le : ∀ j p q, ent j p F → ent j q G → ent p q R)
    (ix : ent i x F) (iy : ent i y G) : x = y := by
  have hx := ((pos.1 _).mp (left.2.1.output_mem_of_pairMember ix)).1
  have hy := ((pos.1 _).mp (right.2.1.output_mem_of_pairMember iy)).1
  apply alg.order.antisymm x y hx hy (le i x y ix iy)
  apply Birth.reflect_order Z alg pos enum onto hy hx
  intro Ω gen gy
  have gl := project_generic Z od left.1 gen
  have gr := project_generic Z od right.1 gen
  rw [← section_pull Z od left.2 gen] at gl
  rw [← section_pull Z od right.2 gen] at gr
  have sub j (hit : Pull_generic_d M F Ω j) : Pull_generic_d M G Ω j := by
    obtain_dep ⟨p,jp,gp⟩ := hit
    obtain_dep ⟨q,hq,jq⟩ := right.2.1.2.2 _ (left.2.1.input_mem_of_pairMember jp)
    exact ⟨q,jq,gen.upward _ _ gp hq ((pos.2 _ _).mpr
      ⟨left.2.1.output_mem_of_pairMember jp,hq,le _ _ _ jp jq⟩)⟩
  have hi := right.2.1.input_mem_of_pairMember iy
  have hit := (gl.mem_iff_compatible_l zf od hi).mpr fun j gj =>
    (gr.mem_iff_compatible_l zf od hi).mp ⟨y,iy,gy⟩ j (sub _ gj)
  obtain_dep ⟨p,ip,gp⟩ := hit
  exact left.2.1.1.2 _ _ _ ip ix ▸ gp

include onto od alg pos in
theoremₛ comparable_paths {Q₁ S₁ R₁ L₁ : M.Domain}
    (front : ProjectSection_d pairs Q₁ S₁ D V p P)
    (back : ProjectSection_d pairs C S Q₁ S₁ q Q)
    (first : ProjectSection_d pairs R₁ L₁ D V r T)
    (last : ProjectSection_d pairs C S R₁ L₁ s W)
    (le : ∀ i a b x y, ent i a P → ent i b T → ent a x Q → ent b y W → ent x y R)
    (ia : ent i a P) (ib : ent i b T) (ax : ent a x Q) (by' : ent b y W) : x = y := by
  obtain_dep ⟨_,_,l,_,low⟩ := join_sections Z back.1 back.2 front.1 front.2
  obtain_dep ⟨_,_,r,_,high⟩ := join_sections Z last.1 last.2 first.1 first.2
  refine comparable_sections Z enum onto od alg pos l r ?_ ((low _ _).mpr ⟨a,ia,ax⟩)
    ((high _ _).mpr ⟨b,ib,by'⟩)
  intro j u v ju jv
  obtain_dep ⟨k,jk,ku⟩ := (low _ _).mp ju
  obtain_dep ⟨l,jl,lv⟩ := (high _ _).mp jv
  exact le _ _ _ _ _ jk jl ku lv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

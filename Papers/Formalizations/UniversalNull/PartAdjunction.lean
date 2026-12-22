import Formalizations.UniversalNull.ColumnHom
import Formalizations.UniversalNull.DirectLimits
import Formalizations.UniversalNull.PositiveSection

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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}

variable (small : BooleanZF.Cba_d pairs B T o) (big : BooleanZF.Cba_d pairs A R z)
    (src : PositivePart_d M B T o D V) (dst : PositivePart_d M A R z C S)
    (hom : BooleanZF.Cbh_d pairs B T o A R z F)
    (inj : ∀ p q x, ent p x F → ent q x F → p = q)

include src dst in
theoremₛ part_projection (pr : Projection_d pairs C R D T f) : Projection_d pairs C S D V f := by
  refine ⟨pr.1,pr.2.1,?_,?_⟩
  · intro p q x y px qy pq
    exact (src.2 _ _).mpr ⟨pr.1.output_mem_of_pairMember px,pr.1.output_mem_of_pairMember qy,
      pr.2.2.1 _ _ _ _ px qy ((dst.2 _ _).mp pq).2.2⟩
  intro p x px y hy yx
  obtain_dep ⟨q,hq,qp,qy⟩ := pr.2.2.2 _ _ px _ hy ((src.2 _ _).mp yx).2.2
  exact ⟨q,hq,(dst.2 _ _).mpr ⟨hq,pr.1.input_mem_of_pairMember px,qp⟩,qy⟩

include src dst in
theoremₛ part_section (pr : Projection_d pairs C R D T f) (s : Section_d pairs C R D T f I) :
    Section_d pairs C S D V f I := by
  refine ⟨s.1,s.2.1,?_⟩
  intro x p q y xp qy
  have law := s.2.2 _ _ _ _ xp qy
  exact ⟨fun xy => (src.2 _ _).mpr ⟨pr.1.output_mem_of_pairMember xp,s.1.input_mem_of_pairMember qy,
      law.mp ((dst.2 _ _).mp xy).2.2⟩,
    fun pq => (dst.2 _ _).mpr ⟨pr.1.input_mem_of_pairMember xp,s.1.output_mem_of_pairMember qy,
      law.mpr ((src.2 _ _).mp pq).2.2⟩⟩

include small big src dst hom inj in
theoremₛ part_adjunction (fi : fn I D C) (lift : ∀ p x, ent p x I → ent p x F) :
    ∃ f, Projection_d pairs C S D V f ∧ Section_d pairs C S D V f I ∧
      ∀ x p, ent x p f ↔ M.mem x C ∧ BooleanZF.Badj_d pairs B T A R F x p := by
  obtain_dep ⟨f,pr,adj⟩ := positive_projection Z small big hom inj src.1 dst.1
  refine ⟨f,part_projection Z src dst pr,part_section Z src dst pr ⟨fi,?_,?_⟩,adj⟩
  · exact fun p x px => (adj _ _).mpr ⟨fi.output_mem_of_pairMember px,
      adjoint_image Z small big hom inj (lift _ _ px)⟩
  exact fun _ _ _ _ xp qy => ((adj _ _).mp xp).2.2.2 _ _ (lift _ _ qy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

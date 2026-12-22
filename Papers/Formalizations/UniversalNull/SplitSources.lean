import Formalizations.UniversalNull.PackedSquare
import Formalizations.UniversalNull.OtherTracks

/-! Construct both section witnesses after isolating one input, including the late vertical factor. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)

include hw py onto bs stage part stage₂ split bs₀ old pos path leg res in
theoremₛ packed_source (hom : Cbh_d pairs D V z D₂ V₂ z r)
    (bij : M.IsSetBijectionFromTo pairs r D D₂) (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r)
    (xv : ent x v g) (vy : ent v y r) :
    SectionSource_d pairs w P I J D₂ V₂ z Φ₂ Ψ₂ Δ₄ y := by
  obtain_dep ⟨K₄,H₄,A₄,T₄,t₄,W₄,C₄,S₄,c₄,f₄,D₄,V₄,F₄,E₄,k₄,Ψ₄,Φ₄,old₂⟩ :=
    random_after_stage Z hw py enum onto old pos
  obtain_dep ⟨r₄,hom₀,bij₀,act₀⟩ :=
    random_fubini Z enum onto w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀
      I₀ J₀ C₀ K₄ H₄ z A₄ T₄ t₄ W₄ C₄ S₄ c₄ f₄ D₄ V₄ F₄ E₄ k₄ Ψ₄ Φ₄ h l hw py bs₀ old pos old₂ split
  obtain_dep ⟨I₂,J₂,part₂⟩ := positive_part Z D₂ V₂ z
  obtain_dep ⟨I₄,J₄,part₄⟩ := positive_part Z D₄ V₄ z
  obtain_dep ⟨g₄,p,δ,sq⟩ := stable_random Z hw py enum onto leg.1 old₂ stage₂ part₄.1 part₂.1
  have path₂ := input_path_of_square Z old₂ stage₂ leg.2 sq
  obtain_dep ⟨u,_,xu⟩ := hom₀.function.2.2 _ (path.1.function.input_mem_of_pairMember xv)
  have uy := packed_natural Z hw py enum onto bs stage part stage₂ split bs₀ old pos path old₂ path₂
    hom bij act hom₀ bij₀ act₀ res xu xv vy
  exact stable_source Z old₂ leg.1 leg.2 sq uy

include hw py onto bs stage part stage₂ in
theoremₛ vertical_source :
    ∃ G, InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ G ∧
      ∀ x y, ent x y G → SectionSource_d pairs w P I J D₂ V₂ z Φ₂ Ψ₂ Φ y := by
  obtain_dep ⟨π,sec⟩ := stage_columns_section Z stage bs part
  obtain_dep ⟨I₂,J₂,part₂⟩ := positive_part Z D₂ V₂ z
  obtain_dep ⟨G,p,δ,sq⟩ := stable_random Z hw py enum onto sec.1 stage stage₂ part.1 part₂.1
  exact ⟨G,input_path_of_square Z stage stage₂ sec.2 sq,fun _ _ => stable_source Z stage sec.1 sec.2 sq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

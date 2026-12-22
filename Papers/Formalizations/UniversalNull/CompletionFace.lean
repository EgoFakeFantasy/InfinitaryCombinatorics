import Formalizations.UniversalNull.SaturatedSquare

/-! Complete a state-preserving square by taking the actual saturated lower algebra in the upper completion. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f) (sec : Section_d pairs C S D V f J)
    (st : OpenPart_d pairs C S A R z U T F) (dm : Dmap_d C S C U T U F)
    (img : Image_d M A f Q) (old : Old_d pairs A R z Q)
    (lo : PositiveCarrier_d pairs Q R z Y N a) (hi : PositiveCarrier_d pairs A R z U T c)
    (pg : CutAdjoint_d pairs U T Y N g)
    (fg : fn G D Y) (comp : Composite_d M J F G)
variable {Φ Ψ : M.Domain}
variable (hb : M.mem b D) (top : ∀ i, M.mem i D → ent i b V)
    (face : LimitFace_d pairs B W t H O k D V C S f L I)
    (tb : ent t b L) (sq : StateSquare_d M w B W t H O k D V b C S f L I)
    (lower : ProjectSection_d pairs Y N B W p Φ)
    (upper : ProjectSection_d pairs U T H O q Ψ)
    (bottom : Composite_d M L G Φ) (above : Composite_d M I F Ψ)

include hw od oc pr sec st dm img old lo pg fg comp hb top face tb sq lower upper
  bottom above in
theoremₛ completion_face (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LimitFace_d pairs B W t H O k Y N U T g Φ Ψ ∧
    StateSquare_d M w B W t H O k Y N a U T g Φ Ψ := by
  obtain_dep ⟨ob,oh,pp,ht,high,⟨_,pl,sl⟩,⟨_,_,si⟩,comm⟩ := face
  have oy := part_order Z st.2.1 old.1 lo.1
  have dg := saturated_dense Z pr sec st dm img old lo pg fg comp
  have ba := saturated_unit Z pr sec st old lo fg comp hb top
  have after := saturated_square Z hw od oc pr sec st dm img old lo pg fg comp enum onto hb top
  have path := square_through_regular Z hw ob ht high od hb top sl.1 (section_regular Z ob pl sl)
    tb enum onto oy lo.2.2.1 lo.2.2.2 fg (dg.regular_l oy) ba sq after bottom above
  refine ⟨⟨ob,oh,pp,ht,high,⟨p,lower⟩,⟨q,upper⟩,?_⟩,path⟩
  have pp' : OnPrincipals_d M F G f g :=
    fun _ _ _ _ => saturated_projection Z sec st img old lo pg fg comp
  exact fun _ _ _ _ => principal_square Z pp' bottom above pg.1.1 si.1 fg comm pr.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

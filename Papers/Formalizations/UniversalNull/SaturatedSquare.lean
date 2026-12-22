import Formalizations.UniversalNull.SaturatedDense
import Formalizations.UniversalNull.DenseSquare
import Formalizations.UniversalNull.RegularRates
import Formalizations.UniversalNull.PathMap

/-! Pass all quotient-state names from a section of a raw order to its actual saturated complete subalgebra. -/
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

include hw od oc pr sec st dm img old lo pg fg comp in
theoremₛ saturated_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V) :
    StateSquare_d M w D V b C S f Y N a U T g G F := by
  have oy := part_order Z st.2.1 old.1 lo.1
  have dg := saturated_dense Z pr sec st dm img old lo pg fg comp
  have unit := saturated_unit Z pr sec st old lo fg comp hb top
  refine dense_square Z hw od oc pr hb top oy lo.2.2.1 lo.2.2.2
    (open_part_order Z st) pg.1 dm st.2.2.2.1 fg (dg.regular_l oy) unit ?_ enum onto
  intro p x i y px pi xy
  obtain_dep ⟨t,_,it⟩ := fg.2.2 _ (pr.1.output_mem_of_pairMember pi)
  have xt := saturated_projection Z sec st img old lo pg fg comp pi px it
  exact pg.1.1.1.2 _ _ _ xt xy ▸ it

include hw od oc pr sec img old in
theoremₛ saturated_prices (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (ro : Regular_d M C S A R z) (alg : Cba_d pairs A R z)
    (fa : Fa_d pairs w D V b C S f) : PricesOver_d pairs w R z Q A := by
  intro Y N a U T c g e
  obtain_dep ⟨F,st,dm⟩ := completion_points Z oc ro alg e.2.1.1
  obtain_dep ⟨G,fg,co⟩ := saturated_points Z od oc pr sec st img e.1
  have sq := saturated_square Z hw od oc pr sec st dm img old e.1 e.2.2 fg co enum onto hb top
  exact fa_of_square Z od oc pr hb top enum onto (part_order Z alg old.1 e.1.1)
    (open_part_order Z st) e.2.2.1 e.1.2.2.1 e.1.2.2.2 fa sq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

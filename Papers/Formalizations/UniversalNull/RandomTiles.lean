import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.CommonRandom
import Formalizations.UniversalNull.SectionPair
import Formalizations.UniversalNull.LiftedTiles

/-! The two actual full random stages over a product square satisfy the rectangle criterion, including for new random sections. -/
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
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (pq : Projection_d pairs E J D V q) (paid : Fa_d pairs w D V b E J q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (lo : ∀ i, M.mem i a ↔ M.mem i H ∧ i ≠ z)
    (hi : ∀ i, M.mem i a₁ ↔ M.mem i H₁ ∧ i ≠ z)
variable {D₀ V₀ o₀ B₀ J₀ p₀ Φ₀ O' O'' Θ P₀ L₀ : M.Domain}
    (part : PositivePart_d M D₀ V₀ o₀ D V)
    (alg : BooleanZF.Cba_d pairs D₀ V₀ o₀)
    (target : BooleanStage_d pairs E J)
    (old : PositivePart_d M H O z a O') (new : PositivePart_d M H₁ O₁ z a₁ O'')
    (king : Section_d pairs E J D V q Δ)
    (left : Projection_d pairs D V P₀ L₀ p₀) (lc : Section_d pairs D V P₀ L₀ p₀ Φ₀)
    (side : Projection_d pairs Q U P₀ L₀ m) (oq : Cond_order_d M Q U Q)
    (second : Projection_d pairs E J Q U r) (right : Section_d pairs E J Q U r Θ)
    (tiles : Tiles_d M P₀ L₀ V U p₀ m q r)

include hw py onto pq one two part alg target old new king left lc side oq second right tiles in
theoremₛ random_tiles :
    ∃ F p I π π₁ s t' u v, StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I ∧
      ProjectSection_d pairs a O' D V π Φ ∧ ProjectSection_d pairs a₁ O'' E J π₁ Φ₁ ∧
      ProjectSection_d pairs a₁ O'' a O' p I ∧
      ProjectSection_d pairs a O' P₀ L₀ s t' ∧ Composite_d M π p₀ s ∧ Composite_d M Φ₀ Φ t' ∧
      ProjectSection_d pairs a₁ O'' Q U u v ∧ Composite_d M π₁ r u ∧ Composite_d M Θ Φ₁ v ∧
      Tiles_d M P₀ L₀ O' U s m p u := by
  obtain_dep ⟨π,pd,sd⟩ := stage_columns_section Z one ⟨D₀,V₀,o₀,alg,part⟩ old
  obtain_dep ⟨π₁,px,sx⟩ := stage_columns_section Z two target new
  obtain_dep ⟨F,p,I,stable⟩ := stable_random Z hw py enum onto pq one two old.1 new.1
  have law := stable
  obtain_dep ⟨_,_,_,_,_,_,_,_,pj,sj,_,_,back,forward,_⟩ := law
  have pj' := part_projection Z old new pj
  have sj' := part_section Z old new pj sj
  obtain_dep ⟨s,t',lower,comp,lift⟩ := join_sections Z pd sd left lc
  obtain_dep ⟨u,v,upper,aux,route⟩ := join_sections Z px sx second right
  exact ⟨F,p,I,π,π₁,s,t',u,v,stable,⟨pd,sd⟩,⟨px,sx⟩,⟨pj',sj'⟩,lower,comp,lift,upper,aux,route,
    lifted_tiles Z side pq second king alg part one.1 oq pd sd px sx pj' sj' tiles comp aux
      (forward Δ king) (fun v i y x vi vy ix => back v i x y vi ix vy)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

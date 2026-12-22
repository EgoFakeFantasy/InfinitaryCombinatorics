import Formalizations.UniversalNull.FibreTop
import Formalizations.UniversalNull.CohenArrival

/-! A cut at birth and in a later diagram, read at the actual fibres and through their complete embeddings. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (book : LayoutBook_d pairs a c u Λ I J O H)
    (tables : TableReading pairs a c I J O H Δ B D₀ K V N S R)
    (named : NamedPoints_d M D₀ N)
    (sys : Fibres M B R B D₀ S)
variable {i₀ i₁ i₂ i₃ j₀ j₁ v₂ k₀ m₀ r₂ r₃ h₂ h₃ f₀ f₁ f₂ f₃ h₄ z₀ z₁ z₂ z₃ z₄
    A₃ A₄ T₂ T₃ T₄ t₂ t₃ P₀ P₁ P₂ P₃ : M.Domain}
variable (vertex : CohenVertex_d pairs w T A₀ T₀ z₀ A₁ T₁ z₁ X G F E W)
    (left : FibreTop_d pairs V R N i₀ t A₀ T₀ z₀ f₀ r₀ h₀ P₀)
    (born : FibreTop_d pairs V R N i₁ e A₁ T₁ z₁ f₁ r₁ h₁ P₁)
    (below : FibreTop_d pairs V R N i₂ d A₂ T₂ z₂ f₂ r₂ h₂ P₂)
    (right : FibreTop_d pairs V R N i₃ s A₃ T₃ z₃ f₃ r₃ h₃ P₃)
    (it : ent i₀ t K) (je : ent i₁ e K)
    (ld : ent i₂ d K) (us : ent i₃ s K)

include tables named vertex left born it je in
theoremₛ placed_birth (step : ent i₁ i₀ Δ) (kept : KeepsTags_d M r₀ h₀ f₀ r₁ h₁ f₁ F) :
    BirthCut_d pairs w T t e R E T₁ W P₁ :=
  read_cohen Z vertex left.2.1 born.2.1
    (fibre_arrow Z tables named it je step left born vertex.2.1 vertex.2.2.1 kept)

include tables named vertex born below right je ld us in
theoremₛ placed_arrival (se : ent i₃ i₁ Δ) (sd : ent i₃ i₂ Δ)
    (mid : BooleanZF.Cba_d pairs A₄ T₄ z₄) (big : BooleanZF.Cba_d pairs A₃ T₃ z₃)
    (cut : BooleanZF.Cbh_d pairs A₁ T₁ z₁ A₄ T₄ z₄ h)
    (mono : ∀ x y p, ent x p h → ent y p h → x = y)
    (inc : BooleanZF.Cbh_d pairs A₄ T₄ z₄ A₃ T₃ z₃ g)
    (inj : ∀ x y p, ent x p g → ent y p g → x = y)
    (comp : Composite_d M h g Θ) (ft : fn Θ A₁ A₃)
    (keep : KeepsTags_d M r₁ h₁ f₁ r₃ h₃ f₃ Θ)
    (inBase : BooleanZF.Cbh_d pairs A₂ T₂ z₂ A₄ T₄ z₄ j)
    (one : ∀ x y p, ent x p j → ent y p j → x = y)
    (along : Composite_d M j g Ψ) (fp : fn Ψ A₂ A₃)
    (labels : KeepsTags_d M r₂ h₂ f₂ r₃ h₃ f₃ Ψ)
    (pos : ∀ x, M.mem x E₀ ↔ M.mem x A₄ ∧ x ≠ z₄)
    (part : ∀ y, M.mem y X₀ ↔ ∃ x, M.mem x A₂ ∧ x ≠ z₂ ∧ ent x y j)
    (move : KeepsFast_d M w E T₁ W E₀ T₄ X₀ h)
    (pull : Pulled_d M P₁ C Q) (fast : Fast_d M w E E W T₁ Q) :
    Fast_d M w s e d R C := by
  have above := fibre_arrow Z tables named je us se born right
    (compose_complete Z cut inc comp ft) (fun _ _ _ => compose_mono comp mono inj) keep
  have under := fibre_arrow Z tables named ld us sd below right
    (compose_complete Z inBase inc along fp) (fun _ _ _ => compose_mono along one inj) labels
  refine arrive_cohen Z vertex born.2.1 mid big right.2.1 above cut mono inc inj comp pos move
    ?_ pull fast
  intro p hp
  obtain_dep ⟨x,hx,px⟩ := below.1.1.1.2.2 _ hp
  obtain_dep ⟨y,_,xy⟩ := inBase.function.2.2 _ hx
  obtain_dep ⟨z,_,yz⟩ := inc.function.2.2 _ (inBase.function.output_mem_of_pairMember xy)
  exact ⟨y,(part _).mpr ⟨x,hx,below.1.2.1 _ _ px,xy⟩,z,yz,
    fun _ _ _ qv => under _ _ _ px ((along _ _).mpr ⟨y,xy,yz⟩) _ _ qv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

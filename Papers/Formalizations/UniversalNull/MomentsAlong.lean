import Formalizations.UniversalNull.SampledTower
import Formalizations.UniversalNull.JointComparison

/-! Agreement of two names compares any two masked means, regardless of their truth tables and panels. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)

include hw onto in
theoremₛ moments_along
    (ba : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
    (reg : Forest.Regular_d M D R B S z) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (nt : NamedCharge_d M w D R b A E o t) (nv : NamedCharge_d M w D R b C L c v)
    (ag : NamedAgreement_d M D R b t h v) (hx : M.mem x A) (hy : M.mem y C)
    (xy : ent x y h) (cost : Charge_d pairs w B S z σ)
    (first : NameMoment_d pairs w D R b B S z σ W t A x r)
    (other : NameMoment_d pairs w D R b B S z σ W v C y s) : ValueEq_d M r s := by
  obtain_dep ⟨T,Q,tr,sw,est⟩ := first
  obtain_dep ⟨U,Q',tv,sq,right⟩ := other
  have same := marks_from_cross Z hx ord reg enum onto hb top nt nv tr tv hy
    (cross_along Z ord hb top nv ag xy)
  obtain_dep ⟨hr,J,I,H',F,f,r',pan,trials,ultra,lim,col,mr,eq⟩ := est
  obtain_dep ⟨g,cg⟩ := column_exists Z enum onto ord hw reg ba tv.1 hy
    (truth_realizations Z ord reg hb top tv nv) pan
  obtain_dep ⟨l,cut⟩ := restrict_votes Z hw cg.1 F W
  obtain_dep ⟨u,mu⟩ := mean_exists Z hw trials cut.1
  have same' := matched_mean Z hw reg tr.1 hx sw same pan trials ultra col cg cut
    (fun _ _ => Iff.rfl) mr mu
  have ru := value_agreement Z hr (mean_real Z hw trials col.1 mr) (mean_real Z hw trials cut.1 mu) eq same' hw
  exact moment_unique Z hw ba hy ord reg enum onto hb top nv tv cost sq
    ⟨hr,J,I,H',F,l,u,pan,trials,ultra,lim,switched_column Z tv.1 hy sq pan cg cut,mu,ru⟩ right

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

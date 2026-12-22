import Formalizations.UniversalNull.GridPrices
import Formalizations.UniversalNull.ProductOrder

/-! Preserve all intermediate cuts using the two embeddings of one fixed product stage. -/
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
variable {B₀ R₀ A₀ T₀ Φ Ψ B₁ B₂ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (mid : Old_d pairs K R₀ o B₁) (sub : M.MemberSubset B₀ B₁)
variable (src : OrderPair_d pairs R₀ o B₀ K U T c H R u r)
    (oa : Cond_order_d M A S A)
    (other : Projection_d pairs A S U T q) (offer : Section_d pairs A S U T q m)
    (grid : Grid_d M H R A S r q D V)
    (pr : Projection_d pairs D V H R j)
    (fst : ∀ x h, ent x h j ↔ M.mem x D ∧ ∃ a, KPair_d M x h a)
    (snd : ∀ x a, ent x a l ↔ M.mem x D ∧ ∃ h, KPair_d M x h a)
    (alg : Cba_d pairs A₀ T₀ z) (ro : Regular_d M D V A₀ T₀ z)
    (col : ColumnMap_d pairs K R₀ o A₀ T₀ z j Φ)
    (hom : Cbh_d pairs K R₀ o A₀ T₀ z Φ)
variable {Y₀ L₀ z₀ : M.Domain}
    (factor : Cba_d pairs Y₀ L₀ z₀)
    (pos : PositiveCarrier_d pairs Y₀ L₀ z₀ A S d)
    (ps : Projection_d pairs D V A S l)
    (col' : ColumnMap_d pairs Y₀ L₀ z₀ A₀ T₀ z l Ψ)
    (hom' : Cbh_d pairs Y₀ L₀ z₀ A₀ T₀ z Ψ)
variable {ν₀ ν₁ χ₀ χ₁ χ₂ χ₃ χ₄ : M.Domain}
open Samples.Pricing

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CarriesCuts_d / carriesCuts_m (w K R o B D A T Φ Y Ψ) in M using I₀ :=
  ⟪(∀ X, old_sat_l(K,R,o,X) → B ⊆ X →
      ∃ Q, old_sat_l(A,T,o,Q) ∧ multiplied_sat_l(K,R,o,D,A,X,Q) ∧
        (∀ x y, entry_sat_l(x,y,Φ) → x ∈ X → y ∈ Q) ∧
        pathMap_sat_l(w,R,o,X,K,T,o,Q,A,Φ) ∧
        (pricesOver_sat_l(w,R,o,X,K) → pricesOver_sat_l(w,T,o,Q,A))) ∧
    (∀ Q, multiplied_sat_l(K,R,o,D,A,B,Q) → exactImage_sat_l(Y,Ψ,Q)) ∧
    (∀ Q, multiplied_sat_l(K,R,o,D,A,K,Q) → Formula.satisfies_extensionalEq_iff_eq(Q,A)) ∧
    ∀ X₁ X₂ Q₁ Q₂, old_sat_l(K,R,o,X₁) → old_sat_l(K,R,o,X₂) → X₁ ⊆ X₂ →
      multiplied_sat_l(K,R,o,D,A,X₁,Q₁) → multiplied_sat_l(K,R,o,D,A,X₂,Q₂) → Q₁ ⊆ Q₂⟫

include hw base left src other offer in
theoremₛ carried_product (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fact : Cba_d pairs Y₀ L₀ o) (right : PositiveCarrier_d pairs Y₀ L₀ o A S d)
    (stage : ProductStage_d pairs U T K R₀ o H R r Y₀ L₀ o A S q
      D V j l A₀ T₀ o E W χ₀ Φ χ₁ χ₂ Ψ χ₃ χ₄) :
    CarriesCuts_d pairs w K R₀ o B₀ D A₀ T₀ Φ Y₀ Ψ ∧
    (Fa_d pairs w U T c A S q →
      PaidLeg_d pairs w K R₀ o A₀ T₀ o Φ ∧ ExtendsPrices_d pairs w K R₀ o A₀ T₀ o Φ) ∧
    (PricesOver_d pairs w R₀ o B₀ K →
      PaidLeg_d pairs w Y₀ L₀ o A₀ T₀ o Ψ ∧ ExtendsPrices_d pairs w Y₀ L₀ o A₀ T₀ o Ψ) := by
  obtain ⟨grid,⟨fst,snd⟩,pj,pl,⟨ro,alg,_⟩,⟨cl,ha,_⟩,⟨cr,hb,_⟩,_⟩ := stage
  have oa := part_order Z fact (fun _ h => h) right.1
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun _ mid sub => grid_family Z hw base left mid sub src oa other offer grid pj fst
      alg ro cl ha enum onto
  · exact fun _ => grid_factor Z base left src other grid snd alg ro fact right pl cr
  · exact fun _ => multiplied_top Z base
  · exact fun _ _ _ _ l m s => multiplied_mono Z base l m s
  · exact add_grid_factor Z hw base left src other grid pj fst alg ro cl ha fact right enum onto
  exact add_grid_column Z hw base left src other grid snd alg ro fact right pl cr hb enum onto

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.CarriedProduct

/-! One common product with coherent copies of every intermediate cut and separate state extensions along the two columns. -/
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
set_predicate AmbientProduct_d / ambientProduct_m () bound in M using I₀ :=
  ⟪∀ w K R o B U T c H L u r Y W A S d q m, Formula.satisfies_isOmega_iff(w) →
    (∀ x, ¬ x ∈ o) → BooleanZF.cba_sat_l(K,R,o) → old_sat_l(K,R,o,B) →
    orderPair_sat_l(R,o,B,K,U,T,c,H,L,u,r) →
    BooleanZF.cba_sat_l(Y,W,o) → positiveCarrier_sat_l(Y,W,o,A,S,d) →
    projectSection_sat_l(A,S,U,T,q,m) →
    ∃ D V j l Z₀ T₀ E V₀ χ Φ p I Ψ g J, Formula.satisfies_isRelation_iff(T₀) ∧
      productStage_sat_l(U,T,K,R,o,H,L,r,Y,W,o,A,S,q,D,V,j,l,Z₀,T₀,o,E,V₀,χ,Φ,p,I,Ψ,g,J) ∧
      (∀ i x y s, entry_sat_l(i,x,m) → entry_sat_l(i,y,Φ) → entry_sat_l(x,s,Ψ) →
        Formula.satisfies_extensionalEq_iff_eq(y,s)) ∧
      carriesCuts_sat_l(w,K,R,o,B,D,Z₀,T₀,Φ,Y,Ψ) ∧
      (fa_sat_l(w,U,T,c,A,S,q) →
        paidLeg_sat_l(w,K,R,o,Z₀,T₀,o,Φ) ∧ extendsPrices_sat_l(w,K,R,o,Z₀,T₀,o,Φ)) ∧
      (pricesOver_sat_l(w,R,o,B,K) →
        paidLeg_sat_l(w,Y,W,o,Z₀,T₀,o,Ψ) ∧ extendsPrices_sat_l(w,Y,W,o,Z₀,T₀,o,Ψ))⟫

theoremₛ ambient_product (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AmbientProduct_d pairs := by
  intro w K R o B U T c H L u r Y W A S d q m hw empty base left src fact pos side
  obtain_dep ⟨a,entry,id⟩ := src.2.2.2
  obtain_dep ⟨D,V,j,l,Z₀,T₀,E,V₀,χ,Φ,p,I,Ψ,g,J,graph,stage⟩ :=
    ordered_product Z src.2.2.1 side.1 base src.2.1.1 fact pos.1 entry side.2
      (part_order Z base left.1 src.1.1) empty
  have all := carried_product Z hw base left src side.1 side.2 enum onto fact pos stage
  refine ⟨D,V,j,l,Z₀,T₀,E,V₀,χ,Φ,p,I,Ψ,g,J,graph,stage,?_,all⟩
  obtain ⟨grid,co,_,_,st,⟨col,_,_,_,_,f⟩,⟨col',_,_,_,_,h⟩,_⟩ := stage
  intro i x y s ix iy xs
  have ii := (id _ _).mpr ⟨side.2.1.input_mem_of_pairMember ix,rfl⟩
  exact shared_columns Z src.2.1.1 st grid co col col' f h pos.1 entry side.2 ii ix
    ((f _ _).mpr ⟨entry.1.output_mem_of_pairMember ii,iy⟩)
    ((h _ _).mpr ⟨side.2.1.output_mem_of_pairMember ix,xs⟩)

def ambientProduct : Sentence := ⟨ambientProduct_m,ambientProduct_m_freeClosed⟩

theoremₛ derives_ambientProduct : Derives ZFC ambientProduct := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (ambientProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (ambient_product z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

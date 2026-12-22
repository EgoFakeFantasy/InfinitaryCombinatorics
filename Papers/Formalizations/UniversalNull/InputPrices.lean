import Formalizations.UniversalNull.ForcePriced
import Formalizations.UniversalNull.TableRadonNikodym
import Formalizations.UniversalNull.TableCoverage

/-! One ground table over the original algebra. Its two conditional charges and the positivity tests work for every later base charge. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)

open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
open Samples.Average
open Samples.Disintegration

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate InputPrices_d / inputPrices_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I' J',
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(Y,L,o) → positivePart_sat_l(Y,L,o,B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I',J') →
    ∃ δ j, priceColumns_sat_l(Y,L,o,B,R,K,H,z,D,V,F,Φ,δ,j) ∧
    ∃ N O I J, RandomInput.full_sat_l(w,P,N,O) ∧ regular_sat_l(N,O,I,J,z) ∧ BooleanZF.cba_sat_l(I,J,z) ∧
    ∃ h g Λ Δ, cellPrice_sat_l(w,P,N,I,J,z,g) ∧ inclusion_sat_l(I,J,z,D,V,z,h) ∧
      closedBook_sat_l(w,P,Λ) ∧ maskBook_sat_l(w,P,N,I,Δ) ∧
      ∃ Q X, rectRows_sat_l(K,D,V,F,h,g,Q) ∧ actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) ∧
      rowFloor_sat_l(w,P,z,B,R,D,V,Φ,Ψ,X) ∧ uniformFloors_sat_l(w,P,z,B,R,D,V,Φ,Ψ,X) ∧
      ∀ A' m, realizesChange_sat_l(w,P,A',m) →
        ∃ r χ, entry_sat_l(A',r,Ψ) ∧ inputChange_sat_l(P,D,V,z,Φ,Ψ,m,r,χ) ∧
          (∀ x y, entry_sat_l(x,y,j) → entry_sat_l(y,y,χ)) ∧
          ∀ E₀ V₀ d, cond_order_sat_l(E₀,V₀,E₀) → d ∈ E₀ →
            pricePersists_sat_l(w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j,E₀,V₀,d)⟫
end

theoremₛ input_prices (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    InputPrices_d zf := by
  intro w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' hw py src pos stage part
  have st := stage
  obtain_dep ⟨_,_,_,base,ba,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨δ,j,cols⟩ := price_columns Z stage src pos
  obtain_dep ⟨N,O,I,J,rand,reg,ground,Λ,_,_,_,h,g,book,_,_,_,_,_,data,hom,mono,_,Q,X,
    rows,table,_,Δ,code,stable⟩ :=
    table_radon_nikodym Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I' J'
      hw py ⟨Y,L,o,src,pos⟩ stage part
  have inc : Inclusion_d pairs I J z D V z h :=
    ⟨⟨hom.function,mono⟩,hom.zero,fun _ _ _ _ x y =>
      hom.toBh_d.mono_l pairs ground.toBoolean_d alg.toBoolean_d x y,hom.neg⟩
  refine ⟨δ,j,cols,N,O,I,J,rand,reg,ground,h,g,Λ,Δ,data,inc,book,code,Q,X,rows,table,
    row_floor Z hw py enum onto stage part table,uniform_floors Z hw py enum onto stage part table,?_⟩
  intro A' m chart
  obtain_dep ⟨r,χ,ar,change,fixed,ready⟩ := stable A' m chart
  refine ⟨r,χ,ar,change,?_,?_⟩
  · intro x y xy
    obtain_dep ⟨v,_,vy⟩ := (cols.2.2.2.1 _ _).mp xy
    exact fixed _ _ vy
  intro E₀ V₀ d od hd
  exact force_priced Z hw enum onto src cols base ba alg ground inc od hd (ready _ _ _ od hd)

def inputPrices : Sentence := ⟨inputPrices_m,inputPrices_m_freeClosed⟩

theoremₛ derives_inputPrices : Derives ZFC inputPrices := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (inputPrices_sat_l (ZFC.models_zf_l z) η).mpr (input_prices z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

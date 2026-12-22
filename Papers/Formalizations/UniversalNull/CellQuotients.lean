import Formalizations.UniversalNull.ForwardBook
import Formalizations.UniversalNull.AvailableSection
import Formalizations.UniversalNull.SamplerPrices

/-! Both quotient projections from a single reverse state and one forward state per table. The forward averaging operation exists for every named base charge. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open RandomInput Prefix Support Compression
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate CellQuotients_d / cellQuotients_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J Q X,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(Y,L,o) → positivePart_sat_l(Y,L,o,B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    ∀ δ j, priceColumns_sat_l(Y,L,o,B,R,K,H,z,D,V,F,Φ,δ,j) →
    (∀ E' T' c' σ, cond_order_sat_l(E',T',E') → c' ∈ E' → (∀ p ∈ E', entry_sat_l(p,c',T')) →
      namedCharge_sat_l(w,E',T',c',Y,L,o,σ) →
        ∃ u, forwardAverage_sat_l(w,E',T',c',Y,L,o,K,H,z,D,V,z,δ,X,σ,u)) ∧
    ∀ P' W' A' R' z' N O l g G H' ν i h G' H'' μ τ Λ,
    cond_order_sat_l(P',W',P') →
    readingBase_sat_l(w,P',W',A',R',z',N,O,l,g,G,H',ν) →
    readingBase_sat_l(w,P',W',D,V,z,I,J,i,h,G',H'',μ) →
    orbitState_sat_l(w,I,J,i,A',R',z',N,G,ν,μ,τ) →
    forwardBook_sat_l(w,P,B,Y,L,o,K,H,D,V,z,δ,X,Ψ,N,O,l,μ,ν,Λ) →
    ∀ U Z' q r, grid_sat_l(N,O,I,J,g,h,U,Z') →
      Insertion.projection_sat_l(U,Z',N,O,q) →
      (∀ x p, entry_sat_l(x,p,q) ↔ x ∈ U ∧ ∃ y, kpair_sat_l(x,p,y)) →
      Insertion.projection_sat_l(U,Z',I,J,r) →
      (∀ x y, entry_sat_l(x,y,r) ↔ x ∈ U ∧ ∃ p, kpair_sat_l(x,p,y)) →
      fa_sat_l(w,N,O,l,U,Z',q) ∧ fa_sat_l(w,I,J,i,U,Z',r)⟫
end

include onto in
theoremₛ cell_quotients : CellQuotients_d zf := by
  intro w P Y L o B R b K H z A T t W C S c f D V F E k Ψ Φ I J Q X hw py base pos stage part
    table δ j cols
  constructor
  · intro E' T' c' σ oe hc high ns
    exact forward_average Z oe stage.2.2.2.2.1 hc high enum onto ns base cols.1.toBh_d
      (available_section Z hw py stage table enum onto oe hc)
  intro P' W' A' R' z' N O l g G H' ν i h G' H'' μ τ Λ op src dst rev book
  obtain_dep ⟨M',cov⟩ := cover_by_rows Z hw py enum onto stage part table base pos cols book
  obtain_dep ⟨M'',tables⟩ := split_tables Z hw enum onto dst cov
  exact sampler_prices Z enum onto w P' W' A' R' z' N O l g G H' ν D V z I J i h G' H'' μ hw op
    src dst ⟨τ,rev⟩ ⟨M'',tables⟩

def cellQuotients : Sentence := ⟨cellQuotients_m,cellQuotients_m_freeClosed⟩

theoremₛ derives_cellQuotients : Derives ZFC cellQuotients := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (cellQuotients_sat_l (ZFC.models_zf_l z) η).mpr (cell_quotients z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

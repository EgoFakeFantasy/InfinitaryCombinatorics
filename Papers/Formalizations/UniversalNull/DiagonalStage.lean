import Formalizations.UniversalNull.ExtendLabels
import Formalizations.UniversalNull.GridMotion

/-! Actual diagonal action, its equivariant column embedding, and compression on the next full random extension. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate DiagonalStage_d / diagonalStage_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
      b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    positivePart_sat_l(D₂,V₂,z,I₂,J₂) →
    ∀ X U F₀ Y L o G Γ π, Formula.satisfies_isCartesianProduct_iff(X,w,P) →
      autGroup_sat_l(X,U,F₀) → BooleanZF.cba_sat_l(Y,L,o) → positivePart_sat_l(Y,L,o,B,R) →
      labelAction_sat_l(F₀,Y,L,G,Γ) → Prefix.spatialBook_sat_l(w,P,F₀,π) →
      ∃ G₁ Γ₁ Q₁ j, labelAction_sat_l(F₀,D,V,G₁,Γ₁) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(G₁,F₀) ∧
        autGroup_sat_l(D,V,G₁) ∧ Support.action_sat_l(D,V,G₁,Q₁) ∧
        columnMap_sat_l(Y,L,o,D,V,z,f,j) ∧
        (∀ σ γ τ, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,τ,Γ₁) → Insertion.equivariant_sat_l(j,γ,τ)) ∧
        spatialLifts_sat_l(w,P,B,R,b,A,T,C,D,V,Γ,Γ₁,π) ∧
        (inputModes_sat_l(w,P,π) → compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ) →
          compresses_sat_l(w,P,I,D₂,V₂,Φ₂,Ψ₂,I₂,Γ₁))⟫

theoremₛ diagonal_stage (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    DiagonalStage_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
    b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂ hw py stage part stage₂ part₂
    X U F₀ Y L o G Γ π cart grp base pos rep book
  have st := stage
  obtain_dep ⟨ord,_,top,src,_,names,pool,step,big,_,_,_,_,pr,proj,reg,_,emb,_⟩ := st
  obtain_dep ⟨Q,act⟩ := label_fixed Z grp rep
  obtain_dep ⟨G₁,Γ₁,Q₁,up,_,group,action,lifts⟩ :=
    label_extension Z hw py cart enum onto ord top names pool step big reg base act pos grp rep book
  obtain_dep ⟨j,col⟩ := column_map Z base pos src pr reg emb
  refine ⟨G₁,Γ₁,Q₁,j,up,family_size Z up.1 up.2.1,group,action,col,?_,lifts,?_⟩
  · intro σ γ τ sg st p q X' Y' pq px qy
    obtain_dep ⟨_,τ',_,_,_,_,st',⟨_,_,_,rev,diag⟩,_⟩ := lifts _ _ sg
    have eq := up.1.1.2 _ _ _ st' st
    subst τ'
    refine (diag.2.2 _ _).mpr ⟨col.1.1.output_mem_of_pairMember px,
      col.1.1.output_mem_of_pairMember qy,?_⟩
    rintro u v ⟨hu,hv,r,s,t,l,m,ur,vt,rt,_⟩
    have tr := ((rev r t).mp rt).2
    exact (col.2.2.2 _ _ qy _ _ ((proj _ _).mpr ⟨hu,s,ur⟩)).trans
      (((label_aut Z rep sg).order _ _ _ _ tr pq).symm.trans
        (col.2.2.2 _ _ px _ _ ((proj _ _).mpr ⟨hv,l,vt⟩)).symm)
  intro mode old
  exact compression_diagonal Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
    b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂
    hw py ⟨Y,L,o,base,pos⟩ stage part stage₂ part₂ Γ Γ₁ π old mode lifts

def diagonalStage : Sentence := ⟨diagonalStage_m,diagonalStage_m_freeClosed⟩

theoremₛ derives_diagonalStage : Derives ZFC diagonalStage := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (diagonalStage_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (diagonal_stage z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.KeyInput
import Formalizations.UniversalNull.Substage
import Formalizations.UniversalNull.DiagonalStage
import Formalizations.UniversalNull.FibreDescent

/-! The induction step constructs both full random stages, the local fixed algebra and its new action without assuming the existence of the next stage. -/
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
set_predicate KeyStep_d / keyStep_m () bound in M using Λ :=
  ⟪∀ w P X U F F₀ Y L z B R b G Γ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    autGroup_sat_l(X,U,F₀) → F₀ ⊆ F → (∀ σ ∈ F₀, fixesKeys_sat_l(σ)) →
    compressedBase_sat_l(w,P,F₀,Y,L,z,B,R,b,G,Γ) → ∀ i ∈ w,
    ∃ D V I J Ψ Φ Γ₁ Q B₁ R₁ b₁ G₂ Γ₂, keyInput_sat_l(w,P,F₀,Y,L,z,B,R,b,Γ,i,D,V,I,J,Ψ,Φ,Γ₁,Q,B₁,R₁,b₁,Γ₂) ∧
      compressedBase_sat_l(w,P,F₀,Q,V,z,B₁,R₁,b₁,G₂,Γ₂)⟫

theoremₛ key_step (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    KeyStep_d pairs := by
  intro w P X U F' F₀ Y L z B R b G Γ hw py cart fam grp sub fix data i hi
  obtain_dep ⟨base,pos,rep,K,H,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,I,J,stage,part,comp⟩ := data
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,stage₂⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨I₂,J₂,part₂⟩ := positive_part Z D₂ V₂ z
  obtain_dep ⟨π,book,chart⟩ := key_book Z hw py cart fam sub hi fix
  have mode : InputModes_d pairs w P π :=
    Or.inr fun _ _ fh => ⟨i,hi,fun _ _ _ _ p => (chart _ _ fh _ _).mpr p⟩
  obtain_dep ⟨G₁,Γ₁,_,j,up,_,_,_,col,equ,lifts,persist⟩ :=
    diagonal_stage Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
      C K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂
      hw py stage part stage₂ part₂ X U F₀ Y L z G Γ π cart grp base pos rep book
  have st := stage
  obtain_dep ⟨_,_,_,src,alg₀,_,_,_,_,_,hc,_,_,pr,_,reg,alg,emb,_⟩ := st
  have hom := column_hom Z base pos src pr reg alg₀ emb col
  obtain_dep ⟨M₁,N,τ,Q,G₂,Γ₂,_,cut,one,res,_,act,_,closed,small,restr,lower⟩ :=
    fibre_descent Z enum onto w P X U F' F₀ D V z I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂
      D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂ G₁ Γ₁ hw py cart fam grp sub fix up alg part stage₂ part₂ i hi
  have localFix := fixed_by_key Z up cut one res act
  obtain_dep ⟨B₁,R₁,sm⟩ := positive_part Z Q V z
  obtain_dep ⟨q,r,ps,id,down⟩ := lower B₁ R₁ sm
  have tmp := stage₂
  obtain_dep ⟨_,hC,top,_⟩ := tmp
  obtain_dep ⟨b₁,K₃,H₀,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₃,G₀,k₀,Ψ₀,Φ₀,cb,old⟩ :=
    substage Z hw py enum onto alg act sm ps.1 hC top reg.2.1
  obtain_dep ⟨I₀,J₀,part₀⟩ := positive_part Z D₀ V₀ z
  have kept := down (persist mode comp) b₁ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₃ G₀ k₀
    Ψ₀ Φ₀ I₀ J₀ old part₀
  exact ⟨D,V,I,J,Ψ,Φ,Γ₁,Q,B₁,R₁,b₁,G₂,Γ₂,
    ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,G₁,j,π,stage,part,comp,up,col,hom,equ,chart,lifts,
      localFix,restr,fun _ hx => key_invariant Z chart lifts localFix hx,q,r,ps,cb,id⟩,
    closed,sm,small,K₃,H₀,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₃,G₀,k₀,Ψ₀,Φ₀,I₀,J₀,old,part₀,kept⟩

def keyStep : Sentence := ⟨keyStep_m,keyStep_m_freeClosed⟩

theoremₛ derives_keyStep : Derives ZFC keyStep := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (keyStep_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (key_step z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.AppendCompression
import Formalizations.UniversalNull.FineMajority
import Formalizations.UniversalNull.FixedInput

/-! The group obtained by the fixed-input construction retains compression.
The map on spatial labels is its ordinary composite with the old map. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate CompressionIdle_d / compressionIdle_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
      b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    positivePart_sat_l(D₂,V₂,z,I₂,J₂) →
    ∀ D₀ V₀ z₀ F₀ Γ G Q H₁ G₁ u, BooleanZF.cba_sat_l(D₀,V₀,z₀) →
      positivePart_sat_l(D₀,V₀,z₀,B,R) → Support.action_sat_l(D₀,V₀,G,Q) →
      Formula.satisfies_isFunctionFromTo_iff(Γ,F₀,G) →
      compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ) → idleFibre_sat_l(P,B,R,b,A,T,H₁) →
      idleGroup_sat_l(B,R,b,C,H₁,D,V,G,G₁,u) →
      ∃ Γ₂, Formula.satisfies_isFunctionFromTo_iff(Γ₂,F₀,G₁) ∧
        Insertion.composite_sat_l(Γ,u,Γ₂) ∧ compresses_sat_l(w,P,I,D₂,V₂,Φ₂,Ψ₂,I₂,Γ₂)⟫

theoremₛ compression_idle (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompressionIdle_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
    b₂ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ I₂ J₂ hw py bs stage part stage₂ part₂
    D₀ V₀ z₀ F₀ Γ G Q H₁ G₁ u base pos act ff old idle new
  obtainₛ Γ₂,fg,rule := ⟪u ∘ Γ⟫ via ff, new.1
  refine ⟨Γ₂,fg,fun _ _ => (rule _ _).trans ⟨And.right,fun ⟨a,xa,ay⟩ =>
    ⟨ff.input_mem_of_pairMember xa,a,xa,ay⟩⟩,?_⟩
  intro X hx i hi U cu ne δ hd
  have tmp := stage
  obtain_dep ⟨ord,hb,top,_⟩ := tmp
  obtain ⟨xd,nz⟩ := (part.1 _).mp hx
  obtain_dep ⟨q,n,a,L,hq,hn,_,ha,cyl,wit⟩ := fine_majority Z hw py enum onto stage xd nz hd
  apply append_compression Z hw py enum onto bs stage part stage₂ part₂ hx hi cu
    (H₁ := L) ⟨n,hn,a,ha,cyl⟩ _ _ (old q hq i hi U cu ne δ hd)
  · exact fun r hr rq => ⟨r,hr,ord.refl _ hr,witness_down ord hq hr rq wit⟩
  intro σ γ sg _
  have hg := ff.output_mem_of_pairMember sg
  obtain_dep ⟨ρ,aut,_,restrict⟩ := positive_action Z base act pos hb top hg
  obtain_dep ⟨τ,_,gt⟩ := new.1.2.2 _ hg
  obtain_dep ⟨l,d,fl,id,cf,named⟩ := idle
  exact ⟨fun p qp => (aut.domain _ _ (restrict _ hq _ qp)).2,
    τ,H₁,l,l,d,(rule _ _).mpr ⟨ff.input_mem_of_pairMember sg,γ,sg,gt⟩,
    ((new.2.2 _ _).mp gt).2,admissible_id Z fl id,cf,named,
    fun x h => (id _ _).mpr ⟨((cyl x).mp h).1,rfl⟩⟩

def compressionIdle : Sentence := ⟨compressionIdle_m,compressionIdle_m_freeClosed⟩

theoremₛ derives_compressionIdle : Derives ZFC compressionIdle := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compressionIdle_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (compression_idle z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.EarlyCompression

/-! Preservation and local density in a directed completion, with possibly different old bases for different conditions. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)
variable {Γ₀ x₁ y₁ v₁ : M.Domain}
open Compression
variable {Ξ₀ Ξ₁ Υ Ξ ι : M.Domain}

variable (M : Structure.{u}) in
set_predicate DirectedColumns_d / directedColumns_m (Ξ) in M :=
  ⟪∀ Δ ∈ Ξ, ∀ Θ ∈ Ξ, ∃ Λ ∈ Ξ,
    (∀ a x, entry_sat_l(a,x,Δ) → ∃ b, entry_sat_l(b,x,Λ)) ∧
    (∀ a x, entry_sat_l(a,x,Θ) → ∃ b, entry_sat_l(b,x,Λ))⟫

theoremₛ refine_columns (early : ∀ r, M.mem r B → EarlyCompression_d pairs w P B R b z Ξ Γ₁ r)
    (dir : DirectedColumns_d M Ξ) (hΔ : M.mem Δ Ξ) : RefinesColumns_d M B R Ξ Δ := by
  intro s hs
  obtain_dep ⟨Θ,hΘ,B₀,R₀,b₀,K₃,H₀,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀,I₀,J₀,
    π,Γ₀,q₀,q₁,_,_,_,ps,_,qq,qr,_⟩ := early s hs
  obtain_dep ⟨Λ,hΛ,left,right⟩ := dir _ hΔ _ hΘ
  obtain_dep ⟨a,aq⟩ := right _ _ qq
  exact ⟨Λ,hΛ,left,a,q₁,aq,ps.2.1.output_mem_of_pairMember qq,qr⟩

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate CompressionLimit_d / compressionLimit_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J Ξ Γ₁,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → directedColumns_sat_l(Ξ) →
    (∀ r ∈ B, earlyCompression_sat_l(w,P,B,R,b,z,Ξ,Γ₁,r)) →
    compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ₁) ∧
    ∀ i ∈ w, ∀ X ∈ I, invariantAt_sat_l(w,P,B,R,b,A,T,C,X,i,Γ₁) →
      ∃ Θ ∈ Ξ, ∃ y ∈ I, entry_sat_l(y,X,J) ∧ inLift_sat_l(D,V,z,Φ,Ψ,Θ,y)⟫

theoremₛ compression_limit (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompressionLimit_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J Ξ Γ₁ hw py bs stage part dir early
  have grow Δ (hΔ : M.mem Δ Ξ) := refine_columns Z early dir hΔ
  constructor
  · intro r hr i hi U cu ne d hd
    exact (early_compression Z hw py enum onto bs stage part early grow hr hi cu ne hd).1
  intro i hi X hx inv
  obtain ⟨xd,nx⟩ := (part.1 _).mp hx
  obtain_dep ⟨U,d,r,⟨n,hn,a,ha,cyl⟩,hd,hr,strong⟩ :=
    robust_tube Z hw py enum onto stage xd nx
  have au := (cyl a).mpr ⟨ha,fun _ _ => Iff.rfl⟩
  exact (early_compression Z hw py enum onto bs stage part early grow hr hi
    (clopen_tube hn cyl) ⟨a,au⟩ hd).2 X hx inv strong

def compressionLimit : Sentence := ⟨compressionLimit_m,compressionLimit_m_freeClosed⟩

theoremₛ derives_compressionLimit : Derives ZFC compressionLimit := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compressionLimit_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (compression_limit z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

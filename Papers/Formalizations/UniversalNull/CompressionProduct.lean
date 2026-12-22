import Formalizations.UniversalNull.CompressionLeg

/-! A fixed-factor product preserves compression and gives the old rectangle in the same random extension. -/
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
variable {Θ₀ θ₀ Ω₀ Λ₀ Ω₁ Λ₁ : M.Domain}

variable (M : Structure.{u}) in
set_predicate FixedSide_d / fixedSide_m (B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ Θ) in M :=
  ⟪(∀ r ∈ B, hasRectangle_sat_l(B,R,Δ,Θ,r)) ∧
    ∀ j s, entry_sat_l(j,s,Θ) → s ∈ B ∧ alongLeg_sat_l(B,R,b,B₀,R₀,b₀,Δ,Γ₀,Γ₁,s)⟫

theoremₛ rectangle_leg (ord : Cond_order_d M B R B)
    (ps : ProjectSection_d pairs B R B₀ R₀ π Δ) (rect : HasRectangle_d M B R Δ Θ r)
    (fix : ∀ j s, ent j s Θ → M.mem s B ∧ AlongLeg_d M B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s) :
    ∃ q₀ q₁ s i, UnderLeg_d M B R B₀ R₀ π Δ r q₀ q₁ s i ∧
      AlongLeg_d M B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s := by
  obtain_dep ⟨a,j,y,s,p,ay,js,hp,py',ps',low⟩ := rect
  obtain ⟨hs,along⟩ := fix j s js
  obtain_dep ⟨i,_,si⟩ := ps.1.1.2.2 _ hs
  obtain_dep ⟨q₀,hq,pq⟩ := ps.1.1.2.2 _ hp
  obtain_dep ⟨q₁,hq₁,qq⟩ := ps.2.1.2.2 _ hq
  have qa := (ps.2.2.2 _ _ _ _ pq ay).mp py'
  have qy := (ps.2.2.2 _ _ _ _ (ps.2.2.1 _ _ qq) ay).mpr qa
  refine ⟨q₀,q₁,s,i,⟨hq,qq,si,ps.1.2.2.1 _ _ _ _ pq si ps',?_⟩,along⟩
  exact fun v hv vq vs => low _ hv
    (ord.trans _ _ _ hv hq₁ (ps.2.1.output_mem_of_pairMember ay) vq qy) vs

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate CompressionProduct_d / compressionProduct_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ Γ₀ Γ₁ Θ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → booleanStage_sat_l(B₀,R₀) →
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) →
    positivePart_sat_l(D₀,V₀,z,I₀,J₀) → projectSection_sat_l(B,R,B₀,R₀,π,Δ) →
    fixedSide_sat_l(B,R,b,B₀,R₀,b₀,Δ,Γ₀,Γ₁,Θ) →
    compresses_sat_l(w,P,B₀,D₀,V₀,Φ₀,Ψ₀,I₀,Γ₀) →
    compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ₁) ∧
    ∃ g q Δ₄, inputPath_sat_l(D₀,V₀,z,Φ₀,Ψ₀,D,V,z,Φ,Ψ,Δ,g) ∧
      projectSection_sat_l(I,J,I₀,J₀,q,Δ₄) ∧
      (∀ i j, entry_sat_l(i,j,Δ₄) ↔ i ∈ I₀ ∧ entry_sat_l(i,j,g)) ∧
      ∀ i ∈ w, ∀ X ∈ I, invariantAt_sat_l(w,P,B,R,b,A,T,C,X,i,Γ₁) →
        hasRectangle_sat_l(I,J,Δ₄,Φ,X)⟫

theoremₛ compression_product (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompressionProduct_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ Γ₀ Γ₁ Θ
    hw py bs stage part bs₀ old pos ps fixed comp
  obtain_dep ⟨g,q,Δ₄,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  have sq' := sq
  obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,im,_,back,_⟩ := sq'
  have leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄ :=
    ⟨part_projection Z pos part pr, part_section Z pos part pr sec⟩
  have dense : DenseLeg_d M B R b B₀ R₀ b₀ π Δ Γ₀ Γ₁ :=
    fun r hr => rectangle_leg Z stage.1 ps (fixed.1 _ hr) fixed.2
  obtain ⟨new,rect⟩ := compression_leg Z hw py enum onto bs stage part bs₀ old pos path leg
    (fun _ _ t => ((im _ _).mp t).2) back ps dense comp
  exact ⟨new,g,q,Δ₄,path,leg,im,rect⟩

def compressionProduct : Sentence := ⟨compressionProduct_m,compressionProduct_m_freeClosed⟩

theoremₛ derives_compressionProduct : Derives ZFC compressionProduct := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compressionProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (compression_product z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

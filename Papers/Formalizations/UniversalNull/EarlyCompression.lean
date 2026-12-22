import Formalizations.UniversalNull.RefineColumns
import Formalizations.UniversalNull.CompressionProduct

/-! Move the seed to an early stage and absorb the final base column by directedness. -/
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

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate EarlyCompression_d / earlyCompression_m (w P B R b z Ξ Γ₁ r) in M using Λ :=
  ⟪∃ Δ ∈ Ξ, ∃ B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Γ₀ q₀ q₁,
    booleanStage_sat_l(B₀,R₀) ∧
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) ∧
    positivePart_sat_l(D₀,V₀,z,I₀,J₀) ∧ projectSection_sat_l(B,R,B₀,R₀,π,Δ) ∧
    alongLeg_sat_l(B,R,b,B₀,R₀,b₀,Δ,Γ₀,Γ₁,b) ∧ entry_sat_l(q₀,q₁,Δ) ∧ entry_sat_l(q₁,r,R) ∧
    compresses_sat_l(w,P,B₀,D₀,V₀,Φ₀,Ψ₀,I₀,Γ₀)⟫
end

theoremₛ under_top (ord : Cond_order_d M B R B) (hb : M.mem b B)
    (top : ∀ x, M.mem x B → ent x b R) (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (hr : M.mem r B) (qq : ent q₀ q₁ Δ) (qr : ent q₁ r R) :
    ∃ i, ent b i π ∧ UnderLeg_d M B R B₀ R₀ π Δ r q₀ q₁ b i := by
  obtain_dep ⟨i,_,bi⟩ := ps.1.1.2.2 _ hb
  have hq := ps.2.1.output_mem_of_pairMember qq
  refine ⟨i,bi,ps.2.1.input_mem_of_pairMember qq,qq,bi,?_,?_⟩
  · exact ps.1.2.2.1 _ _ _ _ (ps.2.2.1 _ _ qq) bi (top _ hq)
  exact fun p hp pq _ => ord.trans _ _ _ hp hq hr pq qr

include hw py onto bs stage part in
theoremₛ early_compression (early : ∀ r, M.mem r B → EarlyCompression_d pairs w P B R b z Ξ Γ₁ r)
    (directed : ∀ Δ, M.mem Δ Ξ → RefinesColumns_d M B R Ξ Δ)
    (hr : M.mem r B) (hi : M.mem i w) (cu : Clopen_d M w P U)
    (ne : ∃ a, M.mem a U) (hd : M.mem d w) :
    CompressAt_d pairs w P D V Φ Ψ I Γ₁ r i U d ∧
    ∀ X, M.mem X I → InvariantAt_d pairs w P B R b A T C X i Γ₁ →
      Robust_d pairs w P B R b X U d r →
      ∃ Θ, M.mem Θ Ξ ∧ ∃ y, M.mem y I ∧ ent y X J ∧ InLift_d pairs D V z Φ Ψ Θ y := by
  obtain_dep ⟨Δ,hΔ,B₀,R₀,b₀,K₃,H₀,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀,I₀,J₀,
    π,Γ₀,q₀,q₁,bs₀,old,pos,ps,along,qq,qr,comp⟩ := early r hr
  obtain_dep ⟨g,q,Δ₄,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  have sq' := sq
  obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,im,_,back,_⟩ := sq'
  have leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄ :=
    ⟨part_projection Z pos part pr, part_section Z pos part pr sec⟩
  obtain_dep ⟨j,_,under⟩ := under_top Z stage.1 stage.2.1 stage.2.2.1 ps hr qq qr
  have source := comp q₀ under.1 i hi U cu ne d hd
  have restrict i j (ij : ent i j Δ₄) := ((im i j).mp ij).2
  refine ⟨compression_up Z hw bs stage part bs₀ old pos path leg restrict back ps under along
    hr hi cu source,?_⟩
  intro X hx inv strong
  have loc := local_leg Z ps old.1 under along inv
  have rect := local_rectangle Z hw py enum onto bs stage part bs₀ old pos path leg restrict back
    ps hx strong loc source
  exact refine_to_lift Z bs stage part (directed Δ hΔ)
    (fun a u au => (in_lift_iff Z hw py stage bs₀ old path ps.2.1 enum onto).mpr
      ⟨a,restrict _ _ au⟩) rect

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

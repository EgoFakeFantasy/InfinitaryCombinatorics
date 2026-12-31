import Formalizations.UniversalNull.ProjectTail
import Formalizations.UniversalNull.LocalCompression

/-! Compression for a single remaining key descends through a complete
inclusion. The same spatial labels and the same moves work on the fixed subalgebra. -/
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
variable {Γ₀ : M.Domain}
variable (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (exactLeg : ∀ i j, ent i j Δ₄ ↔ M.mem i I₀ ∧ ent i j g)

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate CompressKey_d / compressKey_m (w P B D V Φ Ψ I Γ i) in M using Λ :=
  ⟪∀ q ∈ B, ∀ U, CantorMass.clopen_sat_l(w,P,U) → (∃ t, t ∈ U) →
    ∀ d ∈ w, compressAt_sat_l(w,P,D,V,Φ,Ψ,I,Γ,q,i,U,d)⟫
end

variable (M : Structure.{u}) in
set_predicate PreservesKey_d / preservesKey_m (w P Γ i Δ) in M :=
  ⟪∀ σ γ, entry_sat_l(σ,γ,Γ) → localOnly_sat_l(w,P,i,σ) →
    ∀ q x y, entry_sat_l(q,x,Δ) → entry_sat_l(x,y,γ) →
      ∃ p, entry_sat_l(q,p,γ) ∧ entry_sat_l(p,y,Δ)⟫

include stage part old pos path leg ps exactLeg in
theoremₛ drop_key (pres : PreservesKey_d M w P Γ₁ i Δ)
    (key : CompressKey_d pairs w P B D V Φ Ψ I Γ₁ i) :
    CompressKey_d pairs w P B₀ D₀ V₀ Φ₀ Ψ₀ I₀ Γ₁ i := by
  intro q₀ hq U cu ne d hd
  obtain_dep ⟨q₁,hq₁,qq⟩ := ps.2.1.2.2 _ hq
  obtain_dep ⟨m,hm,L,O,o,e,Γ,sm,lay,grid,kept,supp,u,hu,hits⟩ := key q₁ hq₁ U cu ne d hd
  obtain_dep ⟨x,hx,ux⟩ := leg.1.1.2.2 _ hu
  refine ⟨m,hm,L,O,o,e,Γ,sm,lay,grid,kept,supp,x,hx,?_⟩
  apply project_tail Z stage part old pos path leg ps exactLeg hits _ ux
  intro σ γ p sg qp
  obtain ⟨base,loc⟩ := supp _ _ sg
  obtain_dep ⟨p₀,eq,pp⟩ := pres _ _ base (supported_local loc) _ _ _ qq qp
  exact ⟨γ,p₀,sg,eq,pp⟩

include hw py onto stage part old pos ps in
theoremₛ descend_key (pres : PreservesKey_d M w P Γ₁ i Δ)
    (key : CompressKey_d pairs w P B D V Φ Ψ I Γ₁ i) :
    CompressKey_d pairs w P B₀ D₀ V₀ Φ₀ Ψ₀ I₀ Γ₁ i := by
  obtain_dep ⟨g,q,Δ₄,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,im,_⟩ := sq
  have leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄ :=
    ⟨part_projection Z pos part pr, part_section Z pos part pr sec⟩
  exact drop_key Z stage part old pos path leg ps im pres key

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

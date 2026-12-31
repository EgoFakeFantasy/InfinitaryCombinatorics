import Formalizations.UniversalNull.InputCopy
import Formalizations.UniversalNull.SingleTrack

/-! Append a random coordinate by splitting the original bit space and extending the old complete isomorphism. This identifies both sets of clopen events, including null columns. -/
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
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    {K' A' T' t' W' C' S' c' f' F' E' k' r' : M.Domain}
    (src : Cba_d pairs Y' L' z) (pp : PositivePart_d M Y' L' z B' R')
    (leg' : RandomStage_d pairs w P B' R' b' K' H' z A' T' t' W' C' S' c' f' D' V' F' E' k' Ψ' Φ')
    (col : ColumnMap_d pairs Y' L' z D' V' z f' j)
    (iso : Cbh_d pairs D V z Y' L' z r) (bij : M.IsSetBijectionFromTo pairs r D Y')

variable (M : Structure.{u}) in
set_predicate PackedAppend_d / packedAppend_m (w P h l Φ Ψ r j Ψ' r') in M :=
  ⟪(∀ p x y v, entry_sat_l(p,x,Φ) → entry_sat_l(x,y,r) → entry_sat_l(y,v,j) → entry_sat_l(x,v,r')) ∧
    (∀ U W x t y v, bitPull_sat_l(w,P,h,U,W) → entry_sat_l(U,x,Ψ) → entry_sat_l(W,t,Ψ) →
      entry_sat_l(x,y,r) → entry_sat_l(y,v,j) → entry_sat_l(t,v,r')) ∧
    ∀ U W x t, bitPull_sat_l(w,P,l,U,W) → entry_sat_l(U,x,Ψ') → entry_sat_l(W,t,Ψ) → entry_sat_l(t,x,r')⟫

include hw py onto bs stage part split src pp leg' col iso bij in
theoremₛ packed_append :
    ∃ r', Cbh_d pairs D V z D' V' z r' ∧ M.IsSetBijectionFromTo pairs r' D D' ∧
      PackedAppend_d M w P h l Φ Ψ r j Ψ' r' := by
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,two⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨g,fg,bg,act⟩ :=
    random_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J C K₂ H₂ z
      A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l hw py bs stage part two split
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨δ,cols,hom,_⟩ := trivial_input Z hw py enum onto alg part two
  obtain_dep ⟨G,track,link⟩ := packed_track Z hw py enum onto stage part two fg bg act cols hom
  obtain_dep ⟨s,fs,bs',square,cells⟩ := input_copy Z hw py enum onto leg' two alg part src pp iso bij cols col
  obtain_dep ⟨r',fr,br,read⟩ := compose_copy Z fg bg fs bs'
  have send x t y v (xt : ent x t G) (xy : ent x y r) (yv : ent y v j) : ent t v r' := by
    obtain_dep ⟨u,_,tu⟩ := fg.function.2.2 _ (track.1.function.output_mem_of_pairMember xt)
    exact (read _ _).mpr ⟨u,tu,square _ _ _ _ xy ((link _ _).mpr ⟨t,xt,tu⟩) yv⟩
  refine ⟨r',fr,br,fun p x y v px => send x x y v (track.2.2.1 _ _ px),
    fun _ _ x t y v pull ux wt => send x t y v (track.2.2.2 _ _ _ _ pull ux wt),?_⟩
  intro U W x t pull ux wt
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := leg'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev₂,_⟩ := two
  obtain_dep ⟨a,_,ua⟩ := ev₂.1 _ (ev.2 _ _ ux).1
  exact (read _ _).mpr ⟨a,act.2.2 _ _ _ _ pull ua wt,cells _ _ _ ua ux⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

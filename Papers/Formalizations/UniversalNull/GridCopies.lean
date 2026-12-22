import Formalizations.UniversalNull.TrackAvoid
import Formalizations.UniversalNull.SampleChannels

/-! The actual finite address table of a compression test gives a finite family of separated copies. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate GridCopies_d / gridCopies_m (w P L O e D V z Φ Ψ p Y N) in M using Λ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Y,L,D) ∧
    (∀ a i, entry_sat_l(a,i,Y) ↔ a ∈ L ∧ ∃ h G, channel_sat_l(w,O,e,a,h) ∧
       trackMap_sat_l(w,P,h,D,V,z,Φ,Ψ,G) ∧ entry_sat_l(p,i,G)) ∧
    ∀ i, i ∈ N ↔ ∃ a, entry_sat_l(a,i,Y)⟫

include hw py onto bs stage grid in
theoremₛ grid_copies (small : fin L) (hp : M.mem p D) :
    ∃ Y N, GridCopies_d pairs w P L O e D V z Φ Ψ p Y N ∧ M.MemberSubset N D ∧
      fin N ∧ SeparatedCopies_d pairs w P D V z Φ Ψ p N := by
  obtainₛ Y,fy,rule := ⟪a ∈ L ↦ i ∈ D | ∃ h G, channel_sat_l(w,O,e,a,h) ∧
    trackMap_sat_l(w,P,h,D,V,z,Φ,Ψ,G) ∧ entry_sat_l(p,i,G)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨h,ch⟩ := sample_channel Z grid ha grid.2.1
    obtain_dep ⟨l,split⟩ := channel_complement Z grid ha ch
    obtain_dep ⟨G,track⟩ := single_track Z hw py enum onto bs stage split
    obtain_dep ⟨i,_,pi⟩ := track.1.function.2.2 _ hp
    exact ⟨i,h,G,ch,track,pi⟩
  case unique =>
    rintro a _ i j ⟨h,G,ch,one,pi⟩ ⟨l,H',cl,two,pj⟩
    have eq := channel_unique Z ch cl
    subst l
    have same := track_unique Z hw py enum onto bs stage ch.1.1 one two
    exact one.1.function.1.2 _ _ _ pi (same.symm ▸ pj)
  case bound =>
    rintro _ _ _ ⟨_,_,_,track,pi⟩
    exact track.1.function.output_mem_of_pairMember pi
  obtainₛ N,ran := ⟪ranₛ(Y)⟫ via fy.1,fy.2.1
  have hit i (hi : M.mem i N) : ∃ a, M.mem a L ∧ ent a i Y := by
    obtain_dep ⟨a,ai⟩ := (ran i).mp hi
    exact ⟨a,fy.input_mem_of_pairMember ai,ai⟩
  have ontoN : fn Y L N := by
    refine ⟨fy.1,fy.2.1,?_⟩
    intro a ha
    obtain_dep ⟨i,_,ai⟩ := fy.2.2 _ ha
    exact ⟨i,(ran i).mpr ⟨a,ai⟩,ai⟩
  refine ⟨Y,N,⟨fy,rule,ran⟩,?_,ZF.finite_image_l pairs zf hw small ontoN hit,?_⟩
  · intro i hi
    obtain_dep ⟨a,ai⟩ := (ran _).mp hi
    exact fy.output_mem_of_pairMember ai
  intro i hi
  obtain_dep ⟨a,ha,ai⟩ := hit _ hi
  obtain_dep ⟨_,h,G,ch,track,pi⟩ := (rule _ _).mp ai
  obtain_dep ⟨l,split⟩ := channel_complement Z grid ha ch
  refine ⟨h,l,G,split,track,pi,?_⟩
  intro j hj ne
  obtain_dep ⟨b,_,bj⟩ := hit _ hj
  have ab : a ≠ b := fun eq => ne (fy.1.2 _ _ _ bj (eq ▸ ai))
  obtain_dep ⟨_,m,T',cm,other,pj⟩ := (rule _ _).mp bj
  obtain_dep ⟨K,t',inner,comp⟩ := channel_remainder Z split grid ha ab ch cm
  exact ⟨K,t',m,T',inner,comp,other,pj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

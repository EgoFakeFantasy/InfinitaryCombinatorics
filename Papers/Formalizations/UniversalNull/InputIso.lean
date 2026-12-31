import Formalizations.UniversalNull.ClosedEmbedding
import Formalizations.UniversalNull.InputRange

/-! The canonical lift of a Boolean isomorphism to the two full random extensions is onto by generation from columns and clopens. -/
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

include hw py stage onto bs₀ old path in
theoremₛ input_onto (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (ff : fn Δ B₀ B) (full : ∀ p, M.mem p B → ∃ i, ent i p Δ)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y) : M.IsSetBijectionFromTo pairs g D₀ D := by
  refine ⟨⟨path.1.function,inj⟩,?_⟩
  intro y hy
  have gen := stage_generated Z hw py alg pp stage enum onto
  have mem : InLift_d pairs D V z Φ Ψ Δ y := by
    intro N closed cols ev
    refine gen.2.2.2 _ closed ?_ ev y hy
    intro p x hp _ px
    obtain_dep ⟨i,ip⟩ := full _ hp
    exact cols i p x ip px
  obtain_dep ⟨x,xy⟩ := (in_lift_iff Z hw py stage bs₀ old path ff enum onto).mp mem
  exact ⟨x,path.1.function.input_mem_of_pairMember xy,xy⟩

include hw py stage part onto old pos in
theoremₛ input_iso (src : Cba_d pairs Y₀ L z) (pp₀ : PositivePart_d M Y₀ L z B₀ R₀)
    (dst : Cba_d pairs Y T₁ z) (pp : PositivePart_d M Y T₁ z B R)
    (hom : Cbh_d pairs Y₀ L z Y T₁ z h) (bij : M.IsSetBijectionFromTo pairs h Y₀ Y) :
    ∃ Δ g, InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g ∧
      M.IsSetBijectionFromTo pairs g D₀ D ∧ fn Δ B₀ B ∧
      ∀ p q, ent p q Δ ↔ M.mem p B₀ ∧ ent p q h := by
  have whole {A S : M.Domain} : Old_d pairs A S z A :=
    ⟨fun _ h => h,fun _ _ _ h => h.1,fun _ _ _ _ _ h => h.1,fun _ _ _ h => h.1⟩
  obtain_dep ⟨p,Δ,ps,rule⟩ := closed_section Z src dst whole whole hom bij.1.2
    (fun _ _ xy _ => hom.function.output_mem_of_pairMember xy) pp₀ pp
  obtain_dep ⟨g,q,j,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  obtain_dep ⟨_,_,_,_,_,_,_,inj,_⟩ := sq
  refine ⟨Δ,g,path,input_onto Z hw py enum onto stage ⟨Y₀,L,z,src,pp₀⟩ old path dst pp ps.2.1 ?_ inj,
    ps.2.1,rule⟩
  intro y hy
  obtain ⟨ya,ne⟩ := (pp.1 _).mp hy
  obtain_dep ⟨x,hx,xy⟩ := bij.2 _ ya
  exact ⟨x,(rule _ _).mpr ⟨(pp₀.1 _).mpr ⟨hx,fun eq => ne
    (hom.function.1.2 _ _ _ (eq ▸ xy) hom.zero)⟩,xy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

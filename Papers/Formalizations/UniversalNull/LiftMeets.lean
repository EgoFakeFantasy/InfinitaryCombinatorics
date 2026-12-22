import Formalizations.UniversalNull.LiftMajority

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
variable {Φ Ψ π Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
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
    (proj : ProjectSection_d pairs B R B₀ R₀ π Δ)
open Prefix

include hw py onto stage part old path proj in
theoremₛ lift_meets (xx : ent X x g) (box : DyadicBox_d M w P U)
    (pi : ent p i π) (pv : ent p v Φ)
    (majority : HasMajority_d M B₀ R₀ b₀ w X U i)
    (hy : M.mem Y D) (hq : M.mem q B) (pq : ent p q R)
    (wit : MajorityWitness_d M B R b w Y U q) :
    ∃ t, M.mem t I ∧ ent t Y V ∧ ent t x V ∧ ent t v V := by
  have tmp := stage
  obtain_dep ⟨ord,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,_,cols,_⟩ := tmp
  have hp := cols.input_mem_of_pairMember pv
  obtain_dep ⟨a,ma⟩ := alg.meet _ _ (path.1.function.output_mem_of_pairMember xx)
    (cols.output_mem_of_pairMember pv)
  have high := lift_majority Z hw py enum onto stage old path proj xx box pi pv ma majority
  obtain_dep ⟨t,mt⟩ := alg.meet _ _ hy ma.1
  have nz : t ≠ z := by
    intro eq
    exact witness_apart Z hw py enum onto stage hy ma.1 (eq ▸ mt) box hp
      (witness_down ord hq hp pq wit) high
  obtain ⟨ty,ta⟩ := (mt.2 t mt.1).mp (alg.order.refl _ mt.1)
  exact ⟨t,(part.1 t).mpr ⟨mt.1,nz⟩,ty,(ma.2 t mt.1).mp ta⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

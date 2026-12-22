import Formalizations.UniversalNull.BuildIndex
import Formalizations.UniversalNull.IndexPlay
import Formalizations.UniversalNull.StageCatalogue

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
open Samples
variable {Δ W₂ : M.Domain}
variable (ord : fn O I W) (name : fn H I U)
    (someName : ∀ i x h, ent i h H → M.mem x a → ent i x J →
      ∃ r, M.mem r c ∧ ent x r h)
    (oneName : ∀ i x y h r, ent i h H → M.mem x a → M.mem y a →
      ent i x J → ent i y J → ent x r h → ent y r h → x = y)
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (self : ∀ i, M.mem i I → ent i i Δ)
    (trans : ∀ i j l, M.mem i I → M.mem j I → M.mem l I →
      ent i j Δ → ent j l Δ → ent i l Δ)
    (arrows : ∀ i j, M.mem i I → M.mem j I → ent j i Δ → StageArrow_d pairs a J O H i j)
    (weak : ∃ i, M.mem i I ∧ ∀ j, M.mem j I → ent j i Δ)

include hw ord name someName oneName inh self trans arrows weak in
theoremₛ prepare_from_tables
    (sa : M.IsCardinalSuccessor pairs a w)
    (code : ∀ i, M.mem i I → ∃ b X, KPair_d M i b X ∧ M.mem b k ∧
      M.MemberSubset X c ∧ card X a)
    (prices : ∀ i, M.mem i I → StagePrice_d pairs w a J O H i)
    (tower : TowersOn_d pairs a I Δ) :
    ∃ B D K V N S R b F L U₀, TableReading pairs a c I J O H Δ B D K V N S R ∧
      NamedPoints_d M D N ∧ Prepared pairs w a B R D S ∧ M.mem b B ∧
      (∀ p, M.mem p B → ent p b R) ∧ Priced_d pairs w D R ∧
      Catalogue pairs a k c B D F L U₀ ∧
      (∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x) ∧
      (∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X U₀) ∧
      (∀ s t X b, ent s X U₀ → ent t X U₀ → ent s b L → ent t b L → s = t) := by
  obtain_dep ⟨B,D,K,V,N,S,R,b,table,named,sys,hb,unit⟩ :=
    build_index Z ord name someName oneName inh self trans arrows weak
  have price := index_priced Z table self inh named prices
  have prep : Prepared pairs w a B R D S := by
    exact ⟨sys,hw,⟨sa.1,CantorMass.inc Z (sa.1.1.transitive.memberSubset sa.2.1)⟩,
      ZF.cardinal_not_le_member_l pairs zf sa.1 sa.2.1,
      fun _ he => ccc_of_prices Z hw sys price he,
      fun _ he => indexed_play Z sys sa.1.1 (fun _ h => inhabited_stage Z table inh h)
        table.bij table.steps tower he⟩
  obtain_dep ⟨F,L,U₀,cat,read,mark,unique⟩ :=
    index_catalogue Z table.domain table.bij table.hit code
  exact ⟨B,D,K,V,N,S,R,b,F,L,U₀,table,named,prep,hb,unit,price,cat,read,mark,unique⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

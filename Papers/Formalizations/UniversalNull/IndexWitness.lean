import Formalizations.UniversalNull.IndexPreparation
import Formalizations.UniversalNull.CatalogueWitness
import Formalizations.UniversalNull.CutHeights

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable (sa : Ground.Level_d pairs w a) (sk : Ground.Level_d pairs a k)
    (sc : Ground.Level_d pairs k c)
    (code : ∀ i, M.mem i I → ∃ b X, KPair_d M i b X ∧ M.mem b k ∧
      M.MemberSubset X c ∧ card X a)
    (prices : ∀ i, M.mem i I → StagePrice_d pairs w a J O H i)
    (tower : TowersOn_d pairs a I Δ)

include hw py sa sk sc ord name someName oneName inh self trans arrows weak code prices tower in
theoremₛ index_witness (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bk : Book_d M w P T)
    (moves : ∀ B D K V N S R F L Y,
      TableReading pairs a c I J O H Δ B D K V N S R → NamedPoints_d M D N →
      Prepared pairs w a B R D S → Catalogue pairs a k c B D F L Y →
      (∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x) →
      (∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X Y) →
      SupportCuts_d pairs w T c D R S Y ∧ Assembles Z w P c B R D S F L Y) :
    Witness_d (M := M) configuration := by
  obtain_dep ⟨B,D,K,V,N,S,R,b,F,L,Y,table,named,prep,hb,top,price,cat,ser,lab,uniq⟩ :=
    prepare_from_tables Z hw ord name someName oneName inh self trans arrows weak
      sa.1 code prices tower
  obtain ⟨cuts,assemble⟩ := moves _ _ _ _ _ _ _ _ _ _ table named prep cat ser lab
  have ik : M.IsInfiniteCardinal pairs w k :=
    ⟨sk.1.1,CantorMass.trans Z prep.inf.2 (CantorMass.inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1))⟩
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ik sc.1
  have ac := sc.1.1.1.transitive _ sc.1.2.1 _ sk.1.2.1
  obtain_dep ⟨h,height,marks⟩ := cuts_by_support Z cat reg ac cuts
  obtain ⟨_,_,apart⟩ := index_cover Z table.domain table.bij table.hit
  have high := cuts_give_high Z apart named table.total prep.sys marks
  have trace := cuts_give_trace Z apart named table.total prep.sys marks height reg sc.1.2.1 a
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 o ho
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 j hj
  exact catalogue_witness Z py prep sa sk sc height high top bk hj hr sr cat uniq assemble
    enum onto hb ((sj o).mpr (.inr (fun _ => Iff.rfl))) price trace

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

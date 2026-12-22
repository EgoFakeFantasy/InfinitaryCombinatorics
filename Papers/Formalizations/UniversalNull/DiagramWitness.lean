import Formalizations.UniversalNull.DiagramClosure
import Formalizations.UniversalNull.PrintExtensions
import Formalizations.UniversalNull.LayoutLift
import Formalizations.UniversalNull.IndexWitness

/-! The main witness from an internal template family and actual arrows. Serial numbers, inherited ordinal tags, the order and the strategy towers are constructed here. The hypotheses still require the continuous diagram system and the cut and petal operations. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

variable (sa : Ground.Level_d pairs w a) (sk' : Ground.Level_d pairs a k)
    (sc : Ground.Level_d pairs k c)

include hw py sa sk' sc in
theoremₛ diagram_witness (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (book : Book_d M w P T) (u : M.Domain) (layer : H_d pairs k Γ) (dh : M.MemberSubset D Γ)
    (ready : ∀ d, M.mem d D → ∀ θ E v h W, Template_d M d θ E v h W →
      Printable_d pairs w a k θ E v h)
    (supply : ∀ Λ I, M.IsSetInjectionFromTo pairs Λ D k →
      (∀ i, M.mem i I ↔ Layout_d pairs c u Λ i) →
      ∃ D₀ E C, ArrowSystem_d pairs k I D₀ E C ∧
        (∀ i j g, DiagramMap_d M E i j g → ∃ Φ, LiftsTop_d pairs c u Λ i j Φ) ∧
        (∃ i, M.mem i I ∧ ∀ j, M.mem j I → ∃ g, DiagramMap_d M E i j g) ∧
        ∀ J O H Δ, LayoutBook_d pairs a c u Λ I J O H → ArrowForcing_d pairs a I E Δ →
        ∀ B D' K V N S R F L Y,
          TableReading pairs a c I J O H Δ B D' K V N S R → NamedPoints_d M D' N →
          Prepared pairs w a B R D' S → Catalogue pairs a k c B D' F L Y →
          (∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x) →
          (∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X Y) →
          SupportCuts_d pairs w T c D' R S Y ∧ Assembles Z w P c B R D' S F L Y) :
    Witness_d (M := M) configuration := by
  have ia : M.IsInfiniteCardinal pairs w a := ⟨sa.1.1,inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk'.1
  obtain_dep ⟨Λ,col⟩ := CantorMass.trans Z (inc Z dh) (hereditary_codes Z hw ia sk' layer)
  obtain_dep ⟨I,J,O,H,bk⟩ := layout_book Z sc.1.1.1 col a u
  obtain_dep ⟨D₀,E,C,sys,lift,⟨i,hi,weak⟩,moves⟩ := supply Λ I col bk.1
  obtain_dep ⟨Δ,forcing⟩ := arrow_forcing Z reg sk'.1.2.1 sys
  obtain ⟨someName,oneName,inh,code,prices⟩ := layout_properties Z hw sk'.1 col ready bk
  obtain_dep ⟨_,ord⟩ := bk.2.1
  obtain_dep ⟨_,names⟩ := bk.2.2.1
  refine index_witness Z hw py ord names someName oneName inh forcing.2.1.refl
    forcing.2.1.trans ?_ ⟨i,hi,fun j hj => (forcing.1 j i).mpr ⟨hj,hi,weak j hj⟩⟩
    sa sk' sc code prices forcing.2.2 enum onto book (moves J O H Δ bk forcing)
  intro l j _ _ jl
  obtain_dep ⟨g,map⟩ := ((forcing.1 _ _).mp jl).2.2
  obtain_dep ⟨Φ,act⟩ := lift _ _ _ map
  exact stage_of_lift Z col ready bk act

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

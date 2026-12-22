import Formalizations.UniversalNull.SerialEmbedding
import Formalizations.UniversalNull.TaggedPrices
import Formalizations.UniversalNull.StageSerial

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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate StagePrice_d / stagePrice_m (w a J O H i) in M using I₀ :=
  ⟪∃ A T z g h X Y L F, stageAlgebra_sat_l(a,J,O,H,i,A,T,z,g,h) ∧
    trials_sat_l(w,X,Y,L) ∧ panel_sat_l(A,T,z,X,F) ∧ Samples.positive_sat_l(w,A,z,L,F)⟫

/-- Readback of the three tables on the disjoint union. This only
    specifies their graphs, independently of any preservation property. -/
structure TableReading (I₀ : kpair_convention_l.Interpretation M)
    (a c I J O H Δ B D K V N S R : M.Domain) : Prop where
  domain : ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x
  bij : M.IsSetBijectionFromTo I₀ K I D
  hit : ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i
  order : ∀ i v p q x y, ent i v O → M.mem p B → M.mem q B →
      KPair_d M p i x → KPair_d M q i y → (ent p q V ↔ ent x y v)
  names : ∀ i h p x, ent i h H → M.mem p B → KPair_d M p i x →
      ∀ r, ent p r N ↔ M.mem r c ∧ ent x r h
  steps : ∀ i j d e, ent i d K → ent j e K → (ent d e S ↔ ent i j Δ)
  total : ∀ x y, ent x y R ↔ PointsBelow_d M D S V N x y

variable (table : TableReading pairs a c I J O H Δ B D K V N S R)
    (self : ∀ i, M.mem i I → ent i i Δ)
    (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (named : NamedPoints_d M D N)
    (prices : ∀ i, M.mem i I → StagePrice_d pairs w a J O H i)

include table inh in
theoremₛ inhabited_stage (hd : M.mem d D) : ∃ p, M.mem p d := by
  obtain_dep ⟨i,hi,id'⟩ := table.bij.2 _ hd
  exact stage_inhabited Z inh table.domain hi ((table.hit _ _).mp id').2

include table self named prices inh in
theoremₛ index_priced : Priced_d pairs w D R := by
  obtain ⟨_,_,apart⟩ := index_cover Z table.domain table.bij table.hit
  have refl e (he : M.mem e D) : ent e e S := by
    obtain_dep ⟨i,hi,ie⟩ := table.bij.2 _ he
    exact (table.steps _ _ _ _ ie ie).mpr (self _ hi)
  apply prices_from_algebras Z (fun _ h => inhabited_stage Z table inh h)
  intro d hd
  obtain_dep ⟨i,hi,id'⟩ := table.bij.2 _ hd
  obtain_dep ⟨A,T,z,g,h,X,Y,L,F,stage,tr,pan,pos⟩ := prices _ hi
  obtain_dep ⟨Φ,tag,_⟩ := present_stage Z table.domain table.hit table.order id' stage
  refine ⟨A,T,z,Φ,X,Y,L,F,stage.1,⟨tag.1,tag.2.1,tag.2.2.1,?_⟩,tr,pan,pos⟩
  intro p q x y px qy
  exact (at_owner apart refl named table.total hd (tag.1.1.input_mem_of_pairMember px)
    (tag.1.1.input_mem_of_pairMember qy)).trans (tag.2.2.2 _ _ _ _ px qy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

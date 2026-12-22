import Formalizations.UniversalNull.StageTables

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
variable (inh : ∀ i, M.mem i I → ∃ x, M.mem x a ∧ ent i x J)
    (domain : ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x)
variable (bij : M.IsSetBijectionFromTo pairs K I D)
    (hit : ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i)
variable (id' : ent i d K) (active : ∀ x, M.mem x E ↔ M.mem x a ∧ ent i x J)
    (columns : ∀ p q x y, M.mem p B → M.mem q B →
      KPair_d M p i x → KPair_d M q i y → (ent p q V ↔ ent x y v))
    (tag : TaggedTop_d pairs E v A T z g)

include domain hit id' active in
theoremₛ index_values :
    ∃ f, M.IsSetBijectionFromTo pairs f d E ∧
      ∀ p x, ent p x f ↔ M.mem p d ∧ KPair_d M p i x := by
  obtainₛ f,ff,rule := ⟪p ∈ d ↦ x ∈ E | kpair_sat_l(p,i,x)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,_,_,px⟩ := indexed_serial domain hit id' hp
    exact ⟨x,px⟩
  case unique => exact fun _ _ _ _ h j => (kpair_injective_l M h j).2
  case bound =>
    intro p x hp px
    obtain_dep ⟨_,hx,ix,py⟩ := indexed_serial domain hit id' hp
    obtain rfl := (kpair_injective_l M px py).2
    exact (active _).mpr ⟨hx,ix⟩
  refine ⟨f,⟨⟨ff,fun p q x px qx =>
    (pairs).unique ((rule _ _).mp px).2 ((rule _ _).mp qx).2⟩,?_⟩,rule⟩
  intro x hx
  obtain ⟨ha,ix⟩ := (active _).mp hx
  obtain_dep ⟨p,px⟩ := (pairs).total i x
  have hp := (indexed_point hit id' px).mpr ((domain _).mpr
    ⟨i,((hit _ _).mp id').1,x,ha,ix,px⟩)
  exact ⟨p,hp,(rule _ _).mpr ⟨hp,px⟩⟩

include domain hit id' active columns tag in
theoremₛ index_tag :
    ∃ Φ, TaggedTop_d pairs d V A T z Φ ∧
      ∀ p X, ent p X Φ ↔ M.mem p d ∧ ∃ x, KPair_d M p i x ∧ ent x X g := by
  obtain_dep ⟨f,iso,ser⟩ := index_values Z domain hit id' active
  obtainₛ Φ,ff,comp := ⟪g ∘ f⟫ via iso.1.1, tag.1.1
  have law p X : ent p X Φ ↔ M.mem p d ∧ ∃ x, KPair_d M p i x ∧ ent x X g := by
    refine (comp _ _).trans ⟨?_,?_⟩
    · rintro ⟨hp,x,px,xX⟩
      exact ⟨hp,x,((ser _ _).mp px).2,xX⟩
    rintro ⟨hp,x,px,xX⟩
    exact ⟨hp,x,(ser _ _).mpr ⟨hp,px⟩,xX⟩
  refine ⟨Φ,⟨⟨ff,?_⟩,?_,?_,?_⟩,law⟩
  · intro p q X px qx
    obtain_dep ⟨_,x,pi',xX⟩ := (law _ _).mp px
    obtain_dep ⟨_,y,qj,yX⟩ := (law _ _).mp qx
    obtain rfl := tag.1.2 _ _ _ xX yX
    exact (pairs).unique pi' qj
  · intro p X px
    obtain_dep ⟨_,_,_,xX⟩ := (law _ _).mp px
    exact tag.2.1 _ _ xX
  · intro X hx nx
    obtain_dep ⟨x,xX⟩ := tag.2.2.1 _ hx nx
    obtain_dep ⟨p,hp,px⟩ := iso.2 _ (tag.1.1.input_mem_of_pairMember xX)
    exact ⟨p,(comp _ _).mpr ⟨hp,x,px,xX⟩⟩
  intro p q X Y px qy
  obtain_dep ⟨hp,x,pi',xX⟩ := (law _ _).mp px
  obtain_dep ⟨hq,y,qj,yY⟩ := (law _ _).mp qy
  exact (columns _ _ _ _ ((indexed_point hit id' pi').mp hp)
    ((indexed_point hit id' qj).mp hq) pi' qj).trans (tag.2.2.2 _ _ _ _ xX yY)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

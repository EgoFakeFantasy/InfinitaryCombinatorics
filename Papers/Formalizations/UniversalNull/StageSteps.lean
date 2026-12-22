import Formalizations.UniversalNull.StageIndex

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

include bij in
theoremₛ index_steps (O : M.Domain)
    (self : ∀ i, M.mem i I → ent i i O)
    (trans : ∀ i j l, M.mem i I → M.mem j I → M.mem l I →
      ent i j O → ent j l O → ent i l O) :
    ∃ S, (∀ i j d e, ent i d K → ent j e K → (ent d e S ↔ ent i j O)) ∧
      (∀ d, M.mem d D → ent d d S) ∧
      (∀ f e d, M.mem f D → M.mem e D → M.mem d D → ent f e S → ent e d S → ent f d S) := by
  obtainₛ S,_gr,rule := ⟪d,e ∈ D | ∃ i j, entry_sat_l(i,d,K) ∧ entry_sat_l(j,e,K) ∧
    entry_sat_l(i,j,O)⟫ using pairs
  have law i j d e (id' : ent i d K) (je : ent j e K) : ent d e S ↔ ent i j O := by
    refine (rule _ _).trans ⟨?_,fun ij => ⟨bij.1.1.output_mem_of_pairMember id',
      bij.1.1.output_mem_of_pairMember je,i,j,id',je,ij⟩⟩
    rintro ⟨_,_,x,y,xd,ye,xy⟩
    obtain rfl := bij.1.2 _ _ _ id' xd
    obtain rfl := bij.1.2 _ _ _ je ye
    exact xy
  refine ⟨S,law,?_,?_⟩
  · intro d hd
    obtain_dep ⟨i,hi,id'⟩ := bij.2 _ hd
    exact (law _ _ _ _ id' id').mpr (self _ hi)
  intro f e d hf he hd fe ed
  obtain_dep ⟨i,hi,if'⟩ := bij.2 _ hf
  obtain_dep ⟨j,hj,je⟩ := bij.2 _ he
  obtain_dep ⟨l,hl,ld⟩ := bij.2 _ hd
  exact (law _ _ _ _ if' ld).mpr (trans i j l hi hj hl
    ((law _ _ _ _ if' je).mp fe) ((law _ _ _ _ je ld).mp ed))

include hit in
theoremₛ indexed_point (id' : ent i d K) (px : KPair_d M p i x) :
    M.mem p d ↔ M.mem p B :=
  ((((hit _ _).mp id').2 p)).trans ⟨And.left,fun hp => ⟨hp,x,px⟩⟩

include domain hit in
theoremₛ indexed_serial (id' : ent i d K) (hp : M.mem p d) :
    ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x := by
  obtain_dep ⟨hb,_,pp⟩ := (((hit _ _).mp id').2 p).mp hp
  obtain_dep ⟨_,_,x,hx,ix,px⟩ := (domain _).mp hb
  obtain rfl := (kpair_injective_l M pp px).1
  exact ⟨x,hx,ix,px⟩

include domain bij hit in
theoremₛ serial_exists (id' : ent i d K) (hx : M.mem x a) (ix : ent i x J) :
    ∃ p, M.mem p d ∧ KPair_d M p i x := by
  obtain_dep ⟨p,px⟩ := (pairs).total i x
  exact ⟨p,(indexed_point hit id' px).mpr
    ((domain _).mpr ⟨i,bij.1.1.input_mem_of_pairMember id',x,hx,ix,px⟩),px⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

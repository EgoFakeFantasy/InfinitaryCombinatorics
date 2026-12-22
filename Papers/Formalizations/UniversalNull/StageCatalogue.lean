import Formalizations.UniversalNull.StageSerial
import Formalizations.UniversalNull.RowReservoir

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
variable (code : ∀ i, M.mem i I → ∃ b X, KPair_d M i b X ∧ M.mem b k ∧
  M.MemberSubset X c ∧ card X a)

include domain bij hit code in
theoremₛ index_catalogue :
    ∃ F L U, Catalogue pairs a k c B D F L U ∧
      (∀ p x, ent p x F ↔ M.mem p B ∧ ∃ i, KPair_d M p i x) ∧
      (∀ i d b X, ent i d K → KPair_d M i b X → ent d b L ∧ ent d X U) ∧
      (∀ s t X b, ent s X U → ent t X U → ent s b L → ent t b L → s = t) := by
  obtain_dep ⟨F,ff,read,distinct⟩ := index_serial Z domain bij hit
  obtainₛ W,pw := ⟪𝒫(c)⟫
  have value d (hd : M.mem d D) : ∃ i b X, ent i d K ∧ KPair_d M i b X := by
    obtain_dep ⟨i,hi,id'⟩ := bij.2 d hd
    obtain_dep ⟨b,X,bx,_⟩ := code i hi
    exact ⟨i,b,X,id',bx⟩
  have uniq d i j b e X Y (id' : ent i d K) (jd : ent j d K)
      (bx : KPair_d M i b X) (ey : KPair_d M j e Y) : b = e ∧ X = Y :=
    kpair_injective_l M (bij.1.2 i j d id' jd ▸ bx) ey
  have bounds i d b X (id' : ent i d K) (bx : KPair_d M i b X) :
      M.mem b k ∧ M.mem X W ∧ card X a := by
    obtain_dep ⟨e,Y,ey,hk,sub,sm⟩ := code _ (bij.1.1.input_mem_of_pairMember id')
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bx ey
    exact ⟨hk,(pw _).mpr sub,sm⟩
  obtainₛ L,fl,lc := ⟪d ∈ D ↦ b ∈ k | ∃ i X, entry_sat_l(i,d,K) ∧ kpair_sat_l(i,b,X)⟫ using pairs
  case total =>
    intro d hd
    obtain_dep ⟨i,b,X,id',bx⟩ := value _ hd
    exact ⟨b,i,X,id',bx⟩
  case unique =>
    rintro d _ b e ⟨i,X,id',bx⟩ ⟨j,Y,jd,ey⟩
    exact (uniq _ _ _ _ _ _ _ id' jd bx ey).1
  case bound =>
    rintro d b _ ⟨i,X,id',bx⟩
    exact (bounds _ _ _ _ id' bx).1
  obtainₛ U,fu,uc := ⟪d ∈ D ↦ X ∈ W | ∃ i b, entry_sat_l(i,d,K) ∧ kpair_sat_l(i,b,X)⟫ using pairs
  case total =>
    intro d hd
    obtain_dep ⟨i,b,X,id',bx⟩ := value _ hd
    exact ⟨X,i,b,id',bx⟩
  case unique =>
    rintro d _ X Y ⟨i,b,id',bx⟩ ⟨j,e,jd,ey⟩
    exact (uniq _ _ _ _ _ _ _ id' jd bx ey).2
  case bound =>
    rintro d X _ ⟨i,b,id',bx⟩
    exact (bounds _ _ _ _ id' bx).2.1
  have mark i d b X (id' : ent i d K) (bx : KPair_d M i b X) : ent d b L ∧ ent d X U :=
    ⟨(lc _ _).mpr ⟨bij.1.1.output_mem_of_pairMember id',i,X,id',bx⟩,
      (uc _ _).mpr ⟨bij.1.1.output_mem_of_pairMember id',i,b,id',bx⟩⟩
  refine ⟨F,L,U,⟨ff,distinct,fl,⟨W,pw,fu⟩,?_⟩,read,mark,?_⟩
  · intro d X dx
    obtain_dep ⟨_,i,b,id',bx⟩ := (uc _ _).mp dx
    exact (bounds _ _ _ _ id' bx).2.2
  intro s t X b sx tx sb tb
  obtain_dep ⟨_,i,r,is',rx⟩ := (uc _ _).mp sx
  obtain_dep ⟨_,j,l,jt,lx⟩ := (uc _ _).mp tx
  obtain rfl := fl.1.2 _ _ _ sb (mark _ _ _ _ is' rx).1
  obtain rfl := fl.1.2 _ _ _ tb (mark _ _ _ _ jt lx).1
  obtain rfl := (pairs).unique rx lx
  exact bij.1.1.1.2 _ _ _ is' jt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

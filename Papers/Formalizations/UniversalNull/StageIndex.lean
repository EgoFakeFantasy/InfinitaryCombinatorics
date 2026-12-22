import Formalizations.UniversalNull.TagOrders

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

variable (M : Structure.{u}) in
set_predicate StageIndex_d / stageIndex_m (d B i) in M :=
  ⟪∀ p, p ∈ d ↔ p ∈ B ∧ ∃ x, kpair_sat_l(p,i,x)⟫

include Z in
theoremₛ stage_points (I a J : M.Domain) :
    ∃ B, ∀ p, M.mem p B ↔ ∃ i, M.mem i I ∧ ∃ x, M.mem x a ∧ ent i x J ∧ KPair_d M p i x := by
  obtainₛ A,pr := ⟪I × a⟫ using pairs
  obtainₛ B,law := ⟪p ∈ A | ∃ i x, kpair_sat_l(p,i,x) ∧ entry_sat_l(i,x,J)⟫
  refine ⟨B,?_⟩
  intro p
  refine (law _).trans ⟨?_,fun ⟨i,hi,x,hx,ix,px⟩ =>
    ⟨(pr _).mpr ⟨i,hi,x,hx,px⟩,i,x,px,ix⟩⟩
  rintro ⟨hp,i,x,px,ix⟩
  obtain_dep ⟨j,hj,y,hy,py⟩ := (pr _).mp hp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M px py
  exact ⟨i,hj,x,hy,ix,px⟩

include Z domain inh in
theoremₛ stage_inhabited (hi : M.mem i I) (atI : StageIndex_d M d B i) :
    ∃ p, M.mem p d := by
  obtain_dep ⟨x,hx,ix⟩ := inh _ hi
  obtain_dep ⟨p,px⟩ := (pairs).total i x
  exact ⟨p,(atI _).mpr ⟨(domain _).mpr ⟨i,hi,x,hx,ix,px⟩,x,px⟩⟩

theoremₛ stage_apart (atI : StageIndex_d M d B i) (atJ : StageIndex_d M e B j)
    (pd : M.mem p d) (pe : M.mem p e) : i = j := by
  obtain_dep ⟨_,_,px⟩ := (atI p).mp pd
  obtain_dep ⟨_,_,py⟩ := (atJ p).mp pe
  exact (kpair_injective_l M px py).1

include inh domain in
theoremₛ index_stages :
    ∃ D K, M.IsSetBijectionFromTo pairs K I D ∧
      ∀ i d, ent i d K ↔ M.mem i I ∧ StageIndex_d M d B i := by
  obtainₛ Y,powY := ⟪𝒫(B)⟫
  obtainₛ D,law := ⟪d ∈ Y | ∃ i ∈ I, stageIndex_sat_l(d,B,i)⟫
  obtainₛ K,fk,hit := ⟪i ∈ I ↦ d ∈ D | stageIndex_sat_l(d,B,i)⟫ using pairs
  case total =>
    intro i _
    obtainₛ d,cut := ⟪p ∈ B | ∃ x, kpair_sat_l(p,i,x)⟫
    exact ⟨d,cut⟩
  case unique => exact fun _ _ d e h g => Z.1.eq_of_same_members d e fun p => (h p).trans (g p).symm
  case bound =>
    intro i d hi di
    exact (law _).mpr ⟨(powY _).mpr (fun p hp => ((di p).mp hp).1),i,hi,di⟩
  refine ⟨D,K,⟨⟨fk,?_⟩,?_⟩,hit⟩
  · intro i j d id' jd
    obtain ⟨hi,di⟩ := (hit _ _).mp id'
    obtain_dep ⟨p,hp⟩ := stage_inhabited Z inh domain hi di
    exact stage_apart di ((hit _ _).mp jd).2 hp hp
  intro d hd
  obtain_dep ⟨_,i,hi,di⟩ := (law _).mp hd
  exact ⟨i,hi,(hit _ _).mpr ⟨hi,di⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

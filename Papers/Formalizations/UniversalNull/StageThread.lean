import Formalizations.UniversalNull.ChainPassage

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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate StageThread_d / stageThread_m (θ A i p x) in M using I₀ :=
  ⟪(∃ H, Formula.satisfies_isFunctionFromTo_iff(x,θ,H)) ∧
    ∀ k y, entry_sat_l(k,y,x) ↔ k ∈ θ ∧ passage_sat_l(A,i,k,p,y)⟫

set_predicate ThreadUnion_d / threadUnion_m (θ E A X) in M using I₀ :=
  ⟪∀ x, x ∈ X ↔ ∃ i ∈ θ, ∃ p, pointAt_sat_l(E,i,p) ∧ StageThread_d(θ,A,i,p,x)⟫
end

theoremₛ thread_unique (a : StageThread_d pairs θ A i p x) (b' : StageThread_d pairs θ A i p y) :
    x = y := by
  obtain_dep ⟨⟨_,fx⟩,ax⟩ := a
  obtain_dep ⟨⟨_,fy⟩,by'⟩ := b'
  exact fx.1.1.eq_of_pairMember_iff Z.1 fy.1.1 fun k q => (ax _ _).trans (by' _ _).symm

theoremₛ thread_base (hi : M.mem i θ) (a : StageThread_d pairs θ A i p x) : ent i p x :=
  (a.2 _ _).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩

theoremₛ thread_value (a : StageThread_d pairs θ A i p x) (hj : M.mem j θ) : ∃ q, ent j q x := by
  obtain_dep ⟨_,fx⟩ := a.1
  obtain_dep ⟨q,_,jq⟩ := fx.2.2 _ hj
  exact ⟨q,jq⟩

include line

theoremₛ make_thread (hi : M.mem i θ) (hp : PointAt_d M E i p) :
    ∃ x, StageThread_d pairs θ A i p x := by
  obtainₛ B,img,x,fx,col := ⟪j ∈ θ ↦ q | passage_sat_l(A,i,j,p,q)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨q,_,pq⟩ := chain_pass Z line hi hj hp
    exact ⟨q,pq⟩
  case unique => exact fun _ hj _ _ => pass_unique Z line hi hj
  exact ⟨x,⟨B,fx⟩,col⟩

theoremₛ thread_union : ∃ X, ThreadUnion_d pairs θ E A X := by
  let I₀ : kpair_convention_l.Interpretation M := pairs
  have collect (i : M.Domain) (hi : M.mem i θ) :
      ∃ H, ∀ x, M.mem x H ↔ ∃ p, PointAt_d M E i p ∧ StageThread_d pairs θ A i p x := by
    obtain_dep ⟨D,V,e,_⟩ := endpoints _ hi
    obtainₛ H,h := ⟪p ∈ D ↦ x | stageThread_sat_l(θ,A,i,p,x)⟫
    case total => exact fun p hp => make_thread Z line hi ((point_at Z line e p).mpr hp)
    case unique => exact fun _ _ _ _ => thread_unique Z
    refine ⟨H,fun x => (h _).trans ?_⟩
    exact exists_congr fun p => and_congr (point_at Z line e p).symm Iff.rfl
  obtainₛ B,stages := ⟪i ∈ θ ↦ H | ∀ x, x ∈ H ↔
    ∃ p, pointAt_sat_l(E,i,p) ∧ stageThread_sat_l(θ,A,i,p,x)⟫
  case unique => exact fun _ _ U V a b => Z.1.eq_of_same_members U V fun x => (a x).trans (b x).symm
  obtainₛ X,big := ⟪⋃B⟫
  refine ⟨X,fun x => (big x).trans ?_⟩
  constructor
  · rintro ⟨H,hH,hx⟩
    obtain_dep ⟨i,hi,u⟩ := (stages _).mp hH
    exact ⟨i,hi,(u _).mp hx⟩
  rintro ⟨i,hi,t⟩
  obtain_dep ⟨H,u⟩ := collect _ hi
  exact ⟨H,(stages _).mpr ⟨i,hi,u⟩,(u x).mpr t⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

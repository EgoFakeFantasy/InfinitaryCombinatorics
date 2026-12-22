import Formalizations.UniversalNull.LabelCondition
import Formalizations.UniversalNull.MarkVote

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

variable (M : Structure.{u}) in
set_predicate MarkRelation_d / markRelation_m (v L d k P s C W e J μ) in M :=
  ⟪∀ x ∈ P, ∀ p ∈ s, ∀ z ∈ e, atLabel_sat_l(μ,x,p,z) ↔
    ∃ y ∈ C, ∃ a ∈ e, entry_sat_l(y,a,W) ∧ entry_sat_l(z,a,J) ∧
      labelCondition_sat_l(v,L,d,k,x,p,y)⟫

include Z in
theoremₛ mark_relation (v L d k P s C W e J : M.Domain) :
    ∃ μ, MarkRelation_d M v L d k P s C W e J μ := by
  obtainₛ A,pa := ⟪P × s⟫ using pairs
  obtainₛ Y,un := ⟪A ∪ e⟫
  obtainₛ μ,_gr,law := ⟪r,z ∈ Y | ∃ x p, kpair_sat_l(r,x,p) ∧ ∃ y ∈ C, ∃ a ∈ e,
    entry_sat_l(y,a,W) ∧ entry_sat_l(z,a,J) ∧ labelCondition_sat_l(v,L,d,k,x,p,y)⟫ using pairs
  refine ⟨μ,?_⟩
  intro x hx p hp z hz
  constructor
  · rintro ⟨r,key,rz⟩
    obtain_dep ⟨_,_,x',p',key',data⟩ := (law _ _).mp rz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact data
  intro data
  obtain_dep ⟨r,key⟩ := (pairs).total x p
  exact ⟨r,key,(law _ _).mpr ⟨(un r).mpr (.inl ((pa r).mpr ⟨x,hx,p,hp,key⟩)),
    (un _).mpr (.inr hz),x,p,key,data⟩⟩

variable (mark : MarkRelation_d M v L d k P s C W e J μ)
    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)

include mark dense oe gen in
theoremₛ mark_seen (hx : M.mem x P) (hp : M.mem p s) :
    Seen M μ x p Δ ↔ ∃ y, Pull_generic_d M W Δ y ∧ LabelCondition_d M v L d k x p y := by
  constructor
  · rintro ⟨z,gz,lab⟩
    obtain_dep ⟨y,_,a,ha,ya,za,cond⟩ := (mark x hx p hp z (gen.proper _ gz).1).mp lab
    exact ⟨y,⟨a,ya,gen.upward z a gz ha za⟩,cond⟩
  rintro ⟨y,⟨a,ya,ga⟩,cond⟩
  have ha := (gen.proper a ga).1
  exact ⟨a,ga,(mark _ hx _ hp _ ha).mpr
    ⟨y,(dense.domain _ _ ya).1.1,a,ha,ya,oe.refl a ha,cond⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

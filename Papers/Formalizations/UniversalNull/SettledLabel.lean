import Formalizations.UniversalNull.MarkRelation
import Formalizations.UniversalNull.SampleSupport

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
variable (ord : Cond_order_d M e J e) (mark : MarkRelation_d M v V b k P s B W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)

section
variable (M : Structure.{u})
set_predicate LocalHit_d / localHit_m (v V b B W e J k x a p) in M :=
  ⟪∃ y ∈ B, ∃ z ∈ e, entry_sat_l(y,z,W) ∧ entry_sat_l(p,z,J) ∧
    labelCondition_sat_l(v,V,b,k,x,a,y)⟫

set_predicate SettledLabel_d / settledLabel_m (v V b B W e J k x a p) in M :=
  ⟪∀ q ∈ e, entry_sat_l(q,p,J) → ∃ r ∈ e, entry_sat_l(r,q,J) ∧
    LocalHit_d(v,V,b,B,W,e,J,k,x,a,r)⟫
end

include Z in
theoremₛ settled_labels (v V b B W e J k P s : M.Domain) :
    ∃ ν, ∀ x, M.mem x P → ∀ a, M.mem a s → ∀ p, M.mem p e →
      (AtLabel_d M ν x a p ↔ SettledLabel_d M v V b B W e J k x a p) := by
  obtainₛ L,pr := ⟪P × s⟫ using pairs
  obtainₛ X,un := ⟪L ∪ e⟫
  obtainₛ ν,_gr,law := ⟪r,p ∈ X | ∃ x a, kpair_sat_l(r,x,a) ∧
    settledLabel_sat_l(v,V,b,B,W,e,J,k,x,a,p)⟫ using pairs
  refine ⟨ν,?_⟩
  intro x hx a ha p hp
  constructor
  · rintro ⟨r,rx,rp⟩
    obtain_dep ⟨_,_,x',a',rx',h⟩ := (law _ _).mp rp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx rx'
    exact h
  intro settled
  obtain_dep ⟨r,rx⟩ := (pairs).total x a
  exact ⟨r,rx,(law _ _).mpr ⟨(un _).mpr (.inl ((pr _).mpr ⟨x,hx,a,ha,rx⟩)),
    (un _).mpr (.inr hp),x,a,rx,settled⟩⟩

include ord mark in
theoremₛ unsettled_support
    (read : ∀ x, M.mem x P → ∀ a, M.mem a s → ∀ p, M.mem p e →
      (AtLabel_d M ν x a p ↔ SettledLabel_d M v V b B W e J k x a p))
    (support : SampleSupport_d pairs w P ν s R e J k D S z Φ Ψ Λ) :
    SampleSupport_d pairs w P μ s R e J k D S z Φ Ψ Λ := by
  intro m hm a ha r hr q hq U tube X Y L rx qy ul l hl nz lx ly ll
  obtain_dep ⟨x,hx,ax,t,ht,tq,p,hp,pr,lab⟩ :=
    support _ hm _ ha _ hr _ hq _ tube _ _ _ rx qy ul _ hl nz lx ly ll
  obtain_dep ⟨u,hu,up,hit⟩ := (read _ hx _ ht _ hp).mp lab p hp (ord.refl _ hp)
  exact ⟨x,hx,ax,t,ht,tq,u,hu,ord.trans _ _ _ hu hp hr up pr,(mark _ hx _ ht _ hu).mpr hit⟩

include Z mark gen in
theoremₛ settled_seen (hx : M.mem x P) (ha : M.mem a s) (gp : Δ p)
    (settled : SettledLabel_d M v V b B W e J k x a p) : Seen M μ x a Δ := by
  obtainₛ X,cut := ⟪q ∈ e | atLabel_sat_l(μ,x,a,q)⟫
  obtain_dep ⟨r,gr,rx⟩ := gen.meets _ gp X (by
    intro q qp
    obtain_dep ⟨r,hr,rq,hit⟩ := settled _ qp.1 qp.2.2
    exact ⟨r,⟨hr,proper Z hr,rq⟩,(cut _).mpr ⟨hr,(mark _ hx _ ha _ hr).mpr hit⟩⟩)
  exact ⟨r,gr,((cut _).mp rx).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.Generic

/-! Read the projected generic as the occurrences of its lower conditions. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)

include od pr in
theoremₛ projection_events :
    ∃ H, Occurrences_d M D V C S H ∧ ∀ Ω, Generic_d M C S C Ω →
      (fun i => M.mem i D ∧ ∃ p, Ω p ∧ ent i p H) = projected M D V f Ω := by
  obtainₛ B,un := ⟪D ∪ C⟫
  obtainₛ H,rel,read := ⟪i,p ∈ B | ∃ j, entry_sat_l(p,j,f) ∧ entry_sat_l(j,i,V)⟫ using pairs
  have put {p i j} (hi : M.mem i D) (pj : ent p j f) (ji : ent j i V) :=
    (read _ _).mpr ⟨(un _).mpr (.inl hi),(un _).mpr (.inr (pr.1.input_mem_of_pairMember pj)),j,pj,ji⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨p,hp,pi⟩ := pr.2.1 i hi
    exact ⟨p,hp,put hi pi (od.refl _ hi)⟩
  · intro i hi j hj ij p _ ip
    obtain_dep ⟨_,_,k,pk,ki⟩ := (read _ _).mp ip
    exact put hj pk (od.trans _ _ _ (pr.1.output_mem_of_pairMember pk) hi hj ki ij)
  · rintro i hi j hj p _ q _ ip jq ⟨r,rp,rq⟩
    obtain_dep ⟨_,_,k,pk,ki⟩ := (read _ _).mp ip
    obtain_dep ⟨_,_,l,ql,lj⟩ := (read _ _).mp jq
    obtain_dep ⟨a,ha,ra⟩ := pr.1.2.2 r rp.1
    exact ⟨a,⟨ha,proper Z ha,od.trans _ _ _ ha (pr.1.output_mem_of_pairMember pk) hi
      (pr.2.2.1 _ _ _ _ ra pk rp.2.2) ki⟩,od.trans _ _ _ ha (pr.1.output_mem_of_pairMember ql) hj
      (pr.2.2.1 _ _ _ _ ra ql rq) lj⟩
  · intro E dense p hp
    obtain_dep ⟨i,hi,pi⟩ := pr.1.2.2 p hp
    obtain_dep ⟨j,hj,ej,ji⟩ := dense _ hi
    obtain_dep ⟨q,hq,qp,qj⟩ := pr.2.2.2 _ _ pi _ hj ji
    exact ⟨q,hq,qp,j,hj,ej,put hj qj (od.refl _ hj)⟩
  intro Ω _
  funext i
  apply propext
  constructor
  · rintro ⟨hi,p,gp,ip⟩
    obtain_dep ⟨_,_,j,pj,ji⟩ := (read _ _).mp ip
    exact ⟨hi,p,j,gp,pj,ji⟩
  rintro ⟨hi,p,j,gp,pj,ji⟩
  exact ⟨hi,p,gp,put hi pj ji⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

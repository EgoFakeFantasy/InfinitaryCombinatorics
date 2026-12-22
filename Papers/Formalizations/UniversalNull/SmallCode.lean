import Formalizations.UniversalNull.Main
import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.Collapse.RelationMap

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
open YesMetaZFC.SetTheory.InnerModel

variable (M : Structure.{u}) in
set_predicate PointCode_d / pointCode_m (p x a) bound in M :=
  ⟪∃ i R Y f, kpair_sat_l(p,i,R) ∧ wc_map_sat_l(a,R,Y,f) ∧ entry_sat_l(i,x,f)⟫

include Z in
theoremₛ point_code_unique (first : PointCode_d M p x a) (second : PointCode_d M p y a) :
    x = y := by
  obtain_dep ⟨i,R,Y,f,pr,cf,ix⟩ := first
  obtain_dep ⟨j,S,U,g,ps,cg,jy⟩ := second
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr ps
  obtain rfl := cf.graph_unique_l zf cg
  exact (fn0_function_l kp cf.function).1.2 _ _ _ ix jy

theoremₛ point_code (small : Hmem_d pairs k x)
    (sk : M.IsCardinalSuccessor pairs k a) (sq : prod Q a a)
    (power : pow P Q) (codes : prod A a P) : ∃ p, M.mem p A ∧ PointCode_d M p x a := by
  obtain_dep ⟨Y,μ,tc,hμ,sm⟩ := small
  obtain_dep ⟨g,inj⟩ := CantorMass.trans Z sm (ZF.cardinal_succ_bound_l pairs zf sk hμ)
  obtainₛ f,ff,law := ⟪i ∈ a ↦ y ∈ Y | entry_sat_l(y,i,g) ∨
    ((¬ ∃ r, entry_sat_l(r,i,g)) ∧ y = x)⟫ using pairs
  case total =>
    intro i _
    by_cases h : ∃ r, ent r i g
    · obtain_dep ⟨r,ri⟩ := h
      exact ⟨r,.inl ri⟩
    exact ⟨x,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro i _ y z (yi|⟨no,rfl⟩) (zi|⟨miss,rfl⟩)
    · exact inj.2 _ _ _ yi zi
    · exact (miss ⟨_,yi⟩).elim
    · exact (no ⟨_,zi⟩).elim
    · rfl
  case bound =>
    rintro i y _ (yi|⟨_,rfl⟩)
    · exact inj.1.input_mem_of_pairMember yi
    exact tc.2.1
  have onto y (hy : M.mem y Y) : ∃ i, M.mem i a ∧ ent i y f := by
    obtain_dep ⟨i,hi,yi⟩ := inj.1.2.2 y hy
    exact ⟨i,hi,(law _ _).mpr ⟨hi,.inl yi⟩⟩
  obtainₛ R,gr,rule := ⟪i,j ∈ a | ∃ v u, entry_sat_l(i,v,f) ∧ entry_sat_l(j,u,f) ∧ v ∈ u⟫ using pairs
  have hr : M.mem R P := by
    apply (power _).mpr
    intro z hz
    obtain_dep ⟨i,j,ij⟩ := gr.1 _ hz
    obtain_dep ⟨hi,hj,_⟩ := (rule _ _).mp ⟨z,ij,hz⟩
    exact (sq _).mpr ⟨i,hi,j,hj,ij⟩
  have collapse : Wc_map_d a R Y f := by
    refine ⟨tc.1,fn0_of_function_l kp ff,onto,?_⟩
    intro j hj u _ ju v hv
    constructor
    · intro vu
      obtain_dep ⟨i,hi,iv⟩ := onto _ hv
      exact ⟨i,hi,(rule _ _).mpr ⟨hi,hj,v,u,iv,ju,vu⟩,iv⟩
    rintro ⟨i,_,ij,iv⟩
    obtain_dep ⟨_,_,r,t,ir,jt,rt⟩ := (rule _ _).mp ij
    exact ff.1.2 i r v ir iv ▸ ff.1.2 j t u jt ju ▸ rt
  obtain_dep ⟨i,hi,ix⟩ := onto _ tc.2.1
  obtain_dep ⟨p,pr⟩ := (pairs).total i R
  exact ⟨p,(codes _).mpr ⟨i,hi,R,hr,pr⟩,i,R,Y,f,pr,collapse,ix⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

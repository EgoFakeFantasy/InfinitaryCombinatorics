import Formalizations.UniversalNull.FibreIteration
import YesMetaZFC.Model.Forcing.Boolean.DenseGround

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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (nm : FibreName_d M D b f A) (ct : Check_d M b S T)
    (step : Two_step_d M D V D b A T W X Y) (big : Cond_order_d M X Y X)

/- The second coordinate of a decided name need only project above
the deciding condition. Exact lifting supplies a representative projecting
to the condition itself. -/
include od pr top nm ct step big in
theoremₛ fibre_diagonal :
    ∃ F, fn F C X ∧ (∀ p x, ent p x F ↔ M.mem p C ∧
      ∃ i t, ent p i f ∧ Check_d M b p t ∧ KPair_d M x i t) ∧ Dmap_d C S C X Y X F := by
  have hb := step.base
  have below {i} (hi : M.mem i D) : Below_d M D V D i b := ⟨hi,proper Z hi,top _ hi⟩
  have name {p t} (cp : Check_d M b p t) := check_name_l M (check_range_l M zf) hb cp
  obtainₛ F,ff,rule := ⟪p ∈ C ↦ x ∈ X | ∃ i t, entry_sat_l(p,i,f) ∧
    check_sat_l(b,p,t) ∧ kpair_sat_l(x,i,t)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨i,_,pi⟩ := pr.1.2.2 _ hp
    obtain_dep ⟨t,cp,_⟩ := zf_check_l M zf hb p
    obtain_dep ⟨x,xt⟩ := (pairs).total i t
    exact ⟨x,i,t,pi,cp,xt⟩
  case unique =>
    rintro p _ x y ⟨i,t,pi,cp,xt⟩ ⟨j,u,pj,cu,yu⟩
    obtain rfl := pr.1.1.2 _ _ _ pi pj
    obtain rfl := check_unique_l M Z.1 (check_ind_l M zf) b p t u cp cu
    exact (pairs).unique xt yu
  case bound =>
    rintro p x _ ⟨i,t,pi,cp,xt⟩
    have ti := (nm.2 t i).mpr ⟨p,pi,cp⟩
    have hi := pr.1.output_mem_of_pairMember pi
    exact (two_step_mem_l step xt).mpr ⟨(supp_entry_l M step.closed step.root ti).1,below hi,
      mem_force_entry_l od zf hi (name cp) hi ti (od.refl _ hi)⟩
  refine ⟨F,ff,rule,dmap_of_order_l big ?_ ?_ ff.1.2 ?_ ?_⟩
  · exact fun p hp _ => (ff.2.2 p hp).imp fun _ h => h.2
  · intro p x px
    have hp := ff.input_mem_of_pairMember px
    have hx := ff.output_mem_of_pairMember px
    exact ⟨⟨hp,proper Z hp⟩,hx,proper Z hx⟩
  · intro p q x y px qy
    obtain_dep ⟨_,i,t,pi,cp,xt⟩ := (rule _ _).mp px
    obtain_dep ⟨_,j,s,qj,cq,ys⟩ := (rule _ _).mp qy
    have hi := pr.1.output_mem_of_pairMember pi
    refine (two_step_le_l step (ff.output_mem_of_pairMember px) (ff.output_mem_of_pairMember qy)
      xt ys).trans ?_
    exact ⟨fun h => check_rel_reflect_l od zf hb ct cp cq (below hi) h.2,
      fun pq => ⟨⟨hi,proper Z hi,pr.2.2.1 _ _ _ _ pi qj pq⟩,
        check_rel_force_l od zf hb ct cp cq (below hi) pq⟩⟩
  intro x hx _
  obtain_dep ⟨i,s,xs,sw,hi,member⟩ := (step.conditions _).mp hx
  have ns : Name_d M D s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨r,t,k,ri,tk,rk,eq⟩ := member.2 _ (below_refl_l od hi.1 hi.2.1)
  obtain_dep ⟨p,pk,cp⟩ := (nm.2 _ _).mp tk
  obtain_dep ⟨q,hq,qp,qr⟩ := pr.2.2.2 _ _ pk _ ri.1 rk
  obtain_dep ⟨u,cq,_⟩ := zf_check_l M zf hb q
  obtain_dep ⟨y,yu⟩ := (pairs).total r u
  have qy := (rule _ _).mpr ⟨hq,r,u,qr,cq,yu⟩
  have le := check_rel_force_l od zf hb ct cq cp (below ri.1) qp
  have rel := (rel_force_congr_l od zf (name ct) (name cq) (name cp) (name cq) ns ri.1 ri.2.1
    (eq_force_refl_l od zf ri.1 (name cq)) (eq_force_symm_l zf ns (name cp) eq)).mp le
  exact ⟨q,y,qy,(two_step_le_l step (ff.output_mem_of_pairMember qy) hx yu xs).mpr ⟨ri,rel⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

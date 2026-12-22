import Formalizations.UniversalNull.Coordinates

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
open Insertion
variable (first : Projection_d pairs s R I T f)
    (second : Projection_d pairs v R I T g)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TwinGrid_d / twinGrid_m (s v R I T f g C K P Q N) in M using I₀ :=
  ⟪Insertion.projection_sat_l(C,K,s,R,P) ∧ Insertion.projection_sat_l(C,K,s,R,Q) ∧
    Insertion.projection_sat_l(C,K,v,R,N) ∧
    (∀ c p q a, entry_sat_l(c,p,P) → entry_sat_l(c,q,Q) → entry_sat_l(c,a,N) →
      ∃ i, entry_sat_l(p,i,f) ∧ entry_sat_l(q,i,f) ∧ entry_sat_l(a,i,g)) ∧
    ∀ p q a i, entry_sat_l(p,i,f) → entry_sat_l(q,i,f) → entry_sat_l(a,i,g) →
      ∃ c ∈ C, entry_sat_l(c,p,P) ∧ entry_sat_l(c,q,Q) ∧ entry_sat_l(c,a,N)⟫

include first second in
theoremₛ twin_grid (os : Cond_order_d M s R s) (ov : Cond_order_d M v R v) :
    ∃ W J U C K P Q N, Grid_d M s R v R f g W J ∧
      Grid_d M W J W J U U C K ∧ Cond_order_d M C K C ∧
      Projection_d pairs W J v R U ∧ TwinGrid_d pairs s v R I T f g C K P Q N := by
  obtain_dep ⟨W,J,wg⟩ := make_grid Z s R v R f g
  have wo := Insertion.order Z wg os ov
  obtain_dep ⟨D,U,A,fd,fu,_,axes,di,ui⟩ := common_coordinates Z first second wg
  obtain_dep ⟨C,K,cg⟩ := make_grid Z W J W J U U

  obtain_dep ⟨X,Y,N,fx,fy,pr,xy,xn,yn⟩ := common_coordinates Z fu fu cg
  obtain_dep ⟨P,fp,p₁⟩ := Insertion.compose Z fx fd
  obtain_dep ⟨Q,fq,q₁⟩ := Insertion.compose Z fy fd
  refine ⟨W,J,U,C,K,P,Q,N,wg,cg,Insertion.order Z cg wo wo,fu,fp,fq,pr,?_,?_⟩
  · intro c p q a cp cq ca
    obtain_dep ⟨x,cx,xp⟩ := (p₁ _ _).mp cp
    obtain_dep ⟨y,cy,yq⟩ := (q₁ _ _).mp cq
    obtain_dep ⟨x',cx',xa⟩ := (xn _ _).mp ca
    obtain_dep ⟨y',cy',ya⟩ := (yn _ _).mp ca
    obtain rfl := fx.1.1.2 c x x' cx cx'
    obtain rfl := fy.1.1.2 c y y' cy cy'
    obtain_dep ⟨i,_,ai⟩ := second.1.2.2 a (pr.1.output_mem_of_pairMember ca)
    obtain_dep ⟨p',xp',pi⟩ := (di _ _).mp ((ui _ _).mpr ⟨a,xa,ai⟩)
    obtain_dep ⟨q',yq',qi⟩ := (di _ _).mp ((ui _ _).mpr ⟨a,ya,ai⟩)
    obtain rfl := fd.1.1.2 x p p' xp xp'
    obtain rfl := fd.1.1.2 y q q' yq yq'
    exact ⟨i,pi,qi,ai⟩

  intro p q a i pi qi ai
  have ha := second.1.input_mem_of_pairMember ai
  obtain_dep ⟨x,px⟩ := (pairs).total p a
  obtain_dep ⟨y,qy⟩ := (pairs).total q a
  have hx := (wg.1 x).mpr ⟨p,first.1.input_mem_of_pairMember pi,a,ha,px,i,pi,ai⟩
  have hy := (wg.1 y).mpr ⟨q,first.1.input_mem_of_pairMember qi,a,ha,qy,i,qi,ai⟩
  have xa := (axes.2 x a).mpr ⟨hx,p,px⟩
  have ya := (axes.2 y a).mpr ⟨hy,q,qy⟩
  obtain_dep ⟨c,pc⟩ := (pairs).total x y
  have hc := (cg.1 c).mpr ⟨x,hx,y,hy,pc,a,xa,ya⟩
  have cx := (xy.1 c x).mpr ⟨hc,y,pc⟩
  have cy := (xy.2 c y).mpr ⟨hc,x,pc⟩
  exact ⟨c,hc,(p₁ _ _).mpr ⟨x,cx,(axes.1 x p).mpr ⟨hx,a,px⟩⟩,
    (q₁ _ _).mpr ⟨y,cy,(axes.1 y q).mpr ⟨hy,a,qy⟩⟩,(xn _ _).mpr ⟨x,cx,xa⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

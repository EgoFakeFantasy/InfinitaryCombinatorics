import Formalizations.UniversalNull.CohenMotion
import Formalizations.UniversalNull.KeyGroup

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
variable (pr : Ordinary_d pairs D V F J C S)
    (O : Cond_order_d M C S C)
    (pf : Projection_d pairs C S D V f) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (big : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (left : Image_d M A f B) (right : Image_d M A g U)
local_alias "openAt" => fun X => (big.1 X).mp
local_alias "leAt" => big.2.2
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "step" => alg.order.trans
local_alias "meet" => BooleanZF.Meet_d pairs A R

variable (M : Structure.{u}) in
set_predicate RightAction_d / rightAction_m (C η l) in M :=
  ⟪∀ c d, entry_sat_l(c,d,l) ↔ c ∈ C ∧ ∃ a p q, kpair_sat_l(c,a,p) ∧
    kpair_sat_l(d,a,q) ∧ entry_sat_l(p,q,η)⟫

include pr in
theoremₛ right_action (aut : Aut_d M F J F η) :
    ∃ l, Aut_d M C S C l ∧ RightAction_d M C η l := by
  obtainₛ l,ff,read := ⟪c ∈ C ↦ d ∈ C | ∃ a p q, kpair_sat_l(c,a,p) ∧
    kpair_sat_l(d,a,q) ∧ entry_sat_l(p,q,η)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨a,_,p,hp,cp⟩ := (pr.1 c).mp hc
    obtain_dep ⟨q,pq⟩ := aut.total p hp
    obtain_dep ⟨d,dq⟩ := (pairs).total a q
    exact ⟨d,a,p,q,cp,dq,pq⟩
  case unique =>
    rintro c _ d e ⟨a,p,q,cp,dq,pq⟩ ⟨b,s,t,cs,et,st⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cs
    exact (pairs).unique dq ((aut.functional p t q st pq) ▸ et)
  case bound =>
    rintro c d hc ⟨a,p,q,cp,dq,pq⟩
    obtain_dep ⟨b,hb,s,_,cs⟩ := (pr.1 c).mp hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cs
    exact (pr.1 d).mpr ⟨a,hb,q,(aut.domain p q pq).2,dq⟩
  refine ⟨l,aut_of_bij_l Z.1 (KP.exists_pair kp) ⟨⟨ff,?_⟩,?_⟩ ?_ ?_,read⟩
  · intro c d e ce de
    obtain_dep ⟨_,a,p,q,cp,eq,pq⟩ := (read c e).mp ce
    obtain_dep ⟨_,b,s,t,ds,et,st⟩ := (read d e).mp de
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq et
    exact (pairs).unique cp ((aut.injective s p q st pq) ▸ ds)
  · intro d hd
    obtain_dep ⟨a,ha,q,hq,dq⟩ := (pr.1 d).mp hd
    obtain_dep ⟨p,pq⟩ := aut.onto q hq
    obtain_dep ⟨c,cp⟩ := (pairs).total a p
    have hc := (pr.1 c).mpr ⟨a,ha,p,(aut.domain p q pq).1,cp⟩
    exact ⟨c,hc,(read c d).mpr ⟨hc,a,p,q,cp,dq,pq⟩⟩
  · intro c d e u ce du
    obtain_dep ⟨hc,a,p,q,cp,eq,pq⟩ := (read c e).mp ce
    obtain_dep ⟨hd,b,s,t,ds,ut,st⟩ := (read d u).mp du
    have he := ff.output_mem_of_pairMember ce
    have hu := ff.output_mem_of_pairMember du
    rw [pr.2 c d,pr.2 e u,coord cp ds,coord eq ut,aut.order p s q t pq st]
    exact ⟨fun h => ⟨he,hu,h.2.2⟩,fun h => ⟨hc,hd,h.2.2⟩⟩
  intro c d cd
  exact ⟨fun e => (proper Z (ff.input_mem_of_pairMember cd) e).elim,
    fun e => (proper Z (ff.output_mem_of_pairMember cd) e).elim⟩

theoremₛ auto_lift (lift : Forest.Lift_d pairs C A R l h) : Aut_d M A R A h := by
  refine aut_of_bij_l Z.1 (KP.exists_pair kp) lift.1 lift.2.2 ?_
  intro x y xy
  exact ⟨fun e => (proper Z (lift.1.1.1.input_mem_of_pairMember xy) e).elim,
    fun e => (proper Z (lift.1.1.1.output_mem_of_pairMember xy) e).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

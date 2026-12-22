import Formalizations.UniversalNull.FibreOrbit
import Formalizations.UniversalNull.ChargeFamily
import Formalizations.UniversalNull.AdjointSection

/-! Restrict a Boolean motion and prove that the projection to its fixed part is unchanged. -/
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
open Support
variable (op : Cond_order_d M P W P) (right : Projection_d pairs D V P W g)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (alg : BooleanZF.Cba_d pairs B L o) (part : PositivePart_d M B L o D V)
    (act : Action_d pairs B L J U) (sec : Section_d pairs D V P W g I)
    (fix : ∀ p, M.mem p D → (M.mem p U ↔ ∃ i, ent i p I))

variable (M : Structure.{u}) in
set_predicate PartAut_d / partAut_m (D V b l m) in M :=
  ⟪aut_sat_l(D,V,D,m) ∧ entry_sat_l(b,b,m) ∧
    ∀ p q, entry_sat_l(p,q,m) ↔ p ∈ D ∧ entry_sat_l(p,q,l)⟫

include hb top alg part act in
theoremₛ part_aut (hl : M.mem l J) : ∃ m, PartAut_d M D V b l m := by
  obtain_dep ⟨m,aut,bb,sub⟩ := positive_action Z alg act part hb top hl
  refine ⟨m,aut,bb,?_⟩
  intro p q
  refine ⟨fun pq => ?_,fun h => sub _ h.1 _ h.2⟩
  have hp := (aut.domain _ _ pq).1
  obtain_dep ⟨r,_,pr⟩ := (act.1 _ hl).1.1.1.2.2 p ((part.1 _).mp hp).1
  have eq := aut.functional _ _ _ (sub _ hp _ pr) pq
  exact ⟨hp,eq ▸ pr⟩

include right alg part act sec fix in
theoremₛ fixed_under (hl : M.mem l J) (hp : M.mem p D) (hq : M.mem q D)
    (pq : ent p q l) (pi : ent p i g) : ent q i g := by
  have od := part_order Z alg (fun _ h => h) part
  obtain_dep ⟨j,hj,qj⟩ := right.1.2.2 _ hq
  obtain_dep ⟨x,hx,ix⟩ := sec.1.2.2 _ (right.1.output_mem_of_pairMember pi)
  obtain_dep ⟨y,hy,jy⟩ := sec.1.2.2 _ hj
  have stay r k (hr : M.mem r D) (kr : ent k r I) :=
    ((act.2.2.2.2 r).mp ((fix r hr).mpr ⟨k,kr⟩)).2 _ hl
  have cmp r k (hr : M.mem r D) (kr : ent k r I) : ent i k W ↔ ent j k W := by
    rw [← sec.2.2 _ _ _ _ pi kr,← sec.2.2 _ _ _ _ qj kr,
      part.2 _ _,part.2 _ _,and_iff_right hp,and_iff_right hq,and_iff_right hr,and_iff_right hr]
    exact (act.1 _ hl).2 _ _ _ _ pq (stay _ _ hr kr)
  have xy := (sec.2.2 _ _ _ _ (sec.2.1 _ _ ix) jy).mpr
    ((cmp _ _ hy jy).mpr ((sec.2.2 _ _ _ _ (sec.2.1 _ _ jy) jy).mp (od.refl _ hy)))
  have yx := (sec.2.2 _ _ _ _ (sec.2.1 _ _ jy) ix).mpr
    ((cmp _ _ hx ix).mp ((sec.2.2 _ _ _ _ (sec.2.1 _ _ ix) ix).mp (od.refl _ hx)))
  have eq := alg.order.antisymm _ _ ((part.1 _).mp hx).1 ((part.1 _).mp hy).1
    ((part.2 _ _).mp xy).2.2 ((part.2 _ _).mp yx).2.2
  subst y
  exact (right.1.1.2 _ _ _ (sec.2.1 _ _ jy) (sec.2.1 _ _ ix)) ▸ qj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

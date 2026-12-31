import YesMetaZFC.Model.Forcing.Boolean.PrincipalGraph
import Formalizations.UniversalNull.Cylinder
import Formalizations.UniversalNull.TwinProjection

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

include oc pr gen in
theoremₛ live_refine (hp : M.mem p C) (ap : Accepted M f Ω p)
    (dense : Dense_d M C S C (fun r => ent r q S) p) :
    ∃ r, M.mem r C ∧ ent r p S ∧ ent r q S ∧ Accepted M f Ω r := by
  obtain_dep ⟨i,pi,gi⟩ := ap
  obtainₛ E,read := ⟪j ∈ D | ∃ r ∈ C, entry_sat_l(r,p,S) ∧
    entry_sat_l(r,q,S) ∧ entry_sat_l(r,j,f)⟫
  obtain_dep ⟨j,gj,je⟩ := gen.meets i gi E (by
    intro k ki
    obtain_dep ⟨x,xp,xk⟩ := lift_below Z pr pi ki
    obtain_dep ⟨r,rx,rq⟩ := dense x xp
    obtain_dep ⟨j,jk,rj⟩ := lower_below Z pr xk rx
    exact ⟨j,jk,(read j).mpr ⟨jk.1,r,rx.1,
      oc.trans _ _ _ rx.1 xp.1 hp rx.2.2 xp.2.2,rq,rj⟩⟩)
  obtain_dep ⟨_,r,hr,rp,rq,rj⟩ := (read j).mp je
  exact ⟨r,hr,rp,rq,j,rj,gj⟩

include oc pr gen in
theoremₛ live_compatible (pX : Rpr_d C S C p X) (qY : Rpr_d C S C q Y)
    (rx : M.mem r X) (ry : M.mem r Y) (ar : Accepted M f Ω r) :
    ∃ a, M.mem a C ∧ ent a p S ∧ ent a q S ∧ Accepted M f Ω a := by
  obtain_dep ⟨s,hs,sr,sp,as'⟩ :=
    live_refine Z oc pr gen (pX.1.1 r rx).1 ar (pX.dense_l zf oc rx)
  have sy := qY.1.2.1 _ _ (qY.1.1 r ry).1 ⟨hs,proper Z hs,sr⟩ ry
  obtain_dep ⟨a,ha,as₁,aq,aa⟩ := live_refine Z oc pr gen hs as' (qY.dense_l zf oc sy)
  exact ⟨a,ha,oc.trans _ _ _ ha hs (pX.1.1 _ pX.2.1).1 as₁ sp,aq,aa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

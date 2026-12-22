import Formalizations.UniversalNull.LocalPlan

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
open Samples.Pricing
variable (plan : LocalPlan_d pairs w U T C S P O J H D V b A R a f k h F)
    (ou : Cond_order_d M U T U) (oc : Cond_order_d M C S C)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
variable {Λ : M.Domain}

variable (M : Structure.{u}) in
set_predicate Marked_d / marked_m (S H Λ) in M :=
  ⟪∀ u v, entry_sat_l(u,v,Λ) → entry_sat_l(u,v,H) ∧
     ∀ x, entry_sat_l(u,x,H) → ∃ y, entry_sat_l(y,x,S) ∧ entry_sat_l(y,v,S) ∧ entry_sat_l(u,y,H)⟫

include plan in
theoremₛ marked_local (sec : Section_d pairs A R D V f I)
    (match' : ∀ u v, ent u v Λ → ∃ i x, ent u i k ∧ ent v x h ∧ ent i x I)
    (le : ∀ p q, ent p q S → ent p q W) :
    Marked_d M W H Λ := by
  have cl := local_rows Z plan
  obtain ⟨od,_,top,oa,_,roof,pr,km,hm,rows,_⟩ := plan
  have map := ((point_map_iff Z oa roof).mp hm).2
  have low := ((point_map_iff Z od top).mp km).2
  intro u v uv
  obtain_dep ⟨i,a,ui,va,ia⟩ := match' u v uv
  have ai := sec.2.1 _ _ ia
  have hi := (low.domain _ _ ui).2.1
  have hit := (rows _ _).mpr ⟨i,a,i,ui,va,ai,od.refl i hi⟩
  refine ⟨hit,?_⟩
  intro x ux
  obtain_dep ⟨j,b,l,uj,xb,bl,lj⟩ := (rows _ _).mp ux
  obtain rfl := low.functional _ _ _ uj ui
  have hb := (map.domain _ _ xb).2
  have ba := (sec.2.2 _ _ _ _ bl ia).mpr lj
  obtain_dep ⟨y,yx,yv⟩ := map.compat _ _ _ _ xb va ⟨b,below_refl_l oa hb.1 hb.2,ba⟩
  exact ⟨y,le _ _ yx.2.2,le _ _ yv,cl.2.2 _ _ _ yx.1 yx.2.2 ux⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

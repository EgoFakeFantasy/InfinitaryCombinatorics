import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.OrderPrice

/-! Record a charge by its values on principal regular opens. On a positive Boolean presentation these are all the surviving old classes. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Rating_d / rating_m (w C S H) in M using I₀ :=
  ⟪∃ A R z f, Forest.regular_sat_l(C,S,A,R,z) ∧ BooleanZF.cba_sat_l(A,R,z) ∧
    probability_sat_l(w,A,R,z,f) ∧
    ∀ p r, entry_sat_l(p,r,H) ↔ p ∈ C ∧ ∃ X, rpr_sat_l(C,S,C,p,X) ∧ entry_sat_l(X,r,f)⟫
end

variable (oc : Cond_order_d M C S C) (ro : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (pf : Probability_d pairs w A R z f)

include oc ro alg pf in
theoremₛ condition_rates :
    ∃ H, Rating_d pairs w C S H ∧
      ∀ p X r, Rpr_d C S C p X → (ent p r H ↔ ent X r f) := by
  obtain_dep ⟨h,fh,pr⟩ := principal_table Z oc ro
  obtain_dep ⟨P,_,ff⟩ := pf.1
  obtainₛ H,graph,rule := ⟪f ∘ h⟫ via fh, ff
  have law p X r (px : Rpr_d C S C p X) : ent p r H ↔ ent X r f := by
    have hp := (px.1.1 _ px.2.1).1
    refine (rule p r).trans ?_
    constructor
    · rintro ⟨_,Y,py,yr⟩
      exact (pr _ _ py).unique_l zf px ▸ yr
    intro xr
    obtain_dep ⟨Y,_,py⟩ := fh.2.2 p hp
    exact ⟨hp,Y,py,px.unique_l zf (pr _ _ py) ▸ xr⟩
  refine ⟨H,⟨A,R,z,f,ro,alg,pf,?_⟩,law⟩
  intro p r
  constructor
  · intro h
    obtain_dep ⟨hp,X,px,xr⟩ := (rule _ _).mp h
    exact ⟨hp,X,pr _ _ px,xr⟩
  rintro ⟨_,X,px,xr⟩
  exact (law _ _ _ px).mpr xr

include oc in
theoremₛ rating_exists : (∃ H, Rating_d pairs w C S H) ↔ OrderPrice_d pairs w C S := by
  constructor
  · rintro ⟨_,A,R,z,f,ro,alg,pf,_⟩
    exact ⟨A,R,z,f,ro,alg,pf⟩
  rintro ⟨A,R,z,f,ro,alg,pf⟩
  obtain_dep ⟨H,rate,_⟩ := condition_rates Z oc ro alg pf
  exact ⟨H,rate⟩

theoremₛ rating_real (rate : Rating_d pairs w C S H) (pr : ent p r H) :
    UnitReal_d pairs w r := by
  obtain_dep ⟨_,_,_,_,_,_,pf,law⟩ := rate
  obtain_dep ⟨_,_,_,xr⟩ := (law _ _).mp pr
  exact (pf.2.1 _ _ xr).1

include oc in
theoremₛ rating_total (rate : Rating_d pairs w C S H) (hp : M.mem p C) : ∃ r, ent p r H := by
  obtain_dep ⟨_,_,_,_,ro,_,pf,law⟩ := rate
  obtain_dep ⟨_,fn,pr⟩ := principal_table Z oc ro
  obtain_dep ⟨X,hx,px⟩ := fn.2.2 _ hp
  obtain_dep ⟨_,_,ff⟩ := pf.1
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ hx
  exact ⟨r,(law _ _).mpr ⟨hp,X,pr _ _ px,xr⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

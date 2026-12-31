import Formalizations.UniversalNull.CommonRates
import Formalizations.UniversalNull.CarryPattern
import Formalizations.UniversalNull.PatchProbability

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
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (od : Cond_order_d M D V D)
    (unitG : ∀ x r, ent x r G → UnitReal_d pairs w r)
    (cap : ∀ E, fin E → M.MemberSubset E G → CapturedRates_d pairs w D V E)
    (reg : Regular_d M D V B T z) (big : BooleanZF.Cba_d pairs B T z)
    (read : ∀ X r, ent X r g ↔ ∃ x, ent x r G ∧ Rpr_d D V D x X)

include hw od unitG cap reg big read in
theoremₛ paste_probability
    (valid : ∀ X r, ent X r g → M.mem X B ∧ UnitReal_d pairs w r ∧ NonzeroValue_d M r)
    (dense : ∀ Y, M.mem Y B → Y ≠ z → ∃ X r, ent X r g ∧ ent X Y T) :
    ∃ f, Probability_d pairs w B T z f ∧ ∀ X r s, ent X r g → ent X s f → ValueEq_d M r s := by
  apply patch_probability Z hw big valid dense
  intro E fe needed
  have pick X (hx : M.mem X E) : ∃ x r, ent x r G ∧ Rpr_d D V D x X := by
    obtain_dep ⟨r,xr⟩ := needed _ hx
    obtain_dep ⟨x,price,ax⟩ := (read _ _).mp xr
    exact ⟨x,r,price,ax⟩
  obtain_dep ⟨C,S,H,h,j,oc,rate,fh,mon,cmp,fj,src⟩ := common_rates Z hw cap fe pick
  obtain_dep ⟨A,R,o,f,ro,alg,pf,law⟩ := rate
  obtain_dep ⟨L,fl,pr⟩ := principal_table Z oc ro
  obtainₛ k,fk,tab := ⟪L ∘ j⟫ via fj, fl
  have event X Y : ent X Y k ↔ ∃ p, ent X p j ∧ Rpr_d C S C p Y := by
    refine (tab X Y).trans ⟨?_,?_⟩
    · rintro ⟨_,p,xp,py⟩
      exact ⟨p,xp,pr _ _ py⟩
    rintro ⟨p,xp,py⟩
    obtain_dep ⟨W,_,pw⟩ := fl.2.2 _ (fj.output_mem_of_pairMember xp)
    exact ⟨fj.input_mem_of_pairMember xp,p,xp,(pr _ _ pw).unique_l zf py ▸ pw⟩
  have img X p (xp : ent X p j) : ∃ q, ent p q h ∧ Rpr_d D V D q X := by
    obtain_dep ⟨x,_,_,px,ax,_⟩ := src _ _ xp
    exact ⟨x,px,ax⟩
  refine ⟨A,R,o,f,k,fk,alg,pf,fun U st =>
    carry_pattern Z hw oc ro alg st fe fj od reg big fh mon cmp img event,?_⟩
  intro X Y r xy xr
  obtain_dep ⟨p,xp,py⟩ := (event _ _).mp xy
  obtain_dep ⟨x,xr',ax⟩ := (read _ _).mp xr
  obtain_dep ⟨y,t,s,_,ay,yt,ps,ts⟩ := src _ _ xp
  have ys := (rate_at Z law py _).mp ps
  exact ⟨s,ys,value_agreement Z (unitG _ _ xr') (unitG _ _ yt) (pf.2.1 _ _ ys).1
    (agree_event Z hw od unitG cap xr' yt ax ay) ts hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

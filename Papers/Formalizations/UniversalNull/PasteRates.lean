import Formalizations.UniversalNull.PasteProbability

/-! Paste finitely realizable rates on a dense family of conditions. Strict positivity follows from single-entry realizations and density. -/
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

include hw unitG cap in
theoremₛ captured_positive (xr : ent x r G) : M.mem x D ∧ NonzeroValue_d M r := by
  have hr := unitG _ _ xr
  obtain_dep ⟨u,key,ug⟩ := xr
  obtainₛ E,both := ⟪{u,u}⟫
  have eg : M.MemberSubset E G := fun _ e => (Or.elim ((both _).mp e) id id) ▸ ug
  obtain_dep ⟨C,S,H,h,_,⟨_,_,o,_,ro,_,pf,law⟩,fh,_,_,hit⟩ :=
    cap E (Guardrail.finite_pair Z hw both) eg
  obtain_dep ⟨p,s,px,ps,eq⟩ := hit x r ⟨u,key,(both _).mpr (.inl rfl)⟩
  obtain_dep ⟨_,X,ax,xs⟩ := (law _ _).mp ps
  have nz : X ≠ o := fun e => ro.2.1 p (e ▸ ax.2.1)
  have hs := pf.2.1 _ _ xs
  exact ⟨fh.output_mem_of_pairMember px,le_positive Z hw hs.1 hr eq.2 (hs.2.2.2 nz)⟩

include hw od unitG cap in
theoremₛ paste_rates (dense : ∀ y, M.mem y D → ∃ x r, ent x r G ∧ ent x y V) :
    ∃ K, Rating_d pairs w D V K ∧
      ∀ x r s, ent x r G → ent x s K → ValueEq_d M r s := by
  obtain_dep ⟨B,T,z,fam,empty,ord,big⟩ := ropen_completion_l zf od
  have reg : Regular_d M D V B T z := ⟨fam,empty,ord⟩
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ L,un := ⟪B ∪ P⟫
  obtainₛ g,_rel,tab := ⟪X,r ∈ L | ∃ x, entry_sat_l(x,r,G) ∧ rpr_sat_l(D,V,D,x,X)⟫ using pairs
  have read X r : ent X r g ↔ ∃ x, ent x r G ∧ Rpr_d D V D x X := by
    refine (tab X r).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨x,xr,ax⟩
    exact ⟨(un _).mpr (.inl ((fam _).mpr ax.1)),(un _).mpr (.inr
      ((space _).mpr (unitG _ _ xr).1)),x,xr,ax⟩
  have good X r (xr : ent X r g) :
      M.mem X B ∧ UnitReal_d pairs w r ∧ NonzeroValue_d M r := by
    obtain_dep ⟨x,pr,ax⟩ := (read _ _).mp xr
    exact ⟨(fam _).mpr ax.1,unitG _ _ pr,(captured_positive Z hw unitG cap pr).2⟩
  obtain_dep ⟨h,fh,pr⟩ := principal_table Z od reg
  have cover Y (hy : M.mem Y B) (nz : Y ≠ z) : ∃ X r, ent X r g ∧ ent X Y T := by
    obtain_dep ⟨y,yy⟩ := nonempty_open Z reg nz
    have oy := (fam _).mp hy
    obtain_dep ⟨x,r,xr,xy⟩ := dense _ (oy.1 _ yy).1
    have hx := (captured_positive Z hw unitG cap xr).1
    obtain_dep ⟨X,hX,xX⟩ := fh.2.2 _ hx
    have ax := pr _ _ xX
    have hit := oy.2.1 _ _ (oy.1 _ yy).1 ⟨hx,proper Z hx,xy⟩ yy
    exact ⟨X,r,(read _ _).mpr ⟨x,xr,ax⟩,(ord _ _).mpr ⟨hX,hy,ax.2.2 _ oy hit⟩⟩
  obtain_dep ⟨f,pf,keep⟩ := paste_probability Z hw od unitG cap reg big read good cover
  obtain_dep ⟨K,rate,law⟩ := condition_rates Z od reg big pf
  refine ⟨K,rate,?_⟩
  intro x r s xr xs
  obtain_dep ⟨X,_,xX⟩ := fh.2.2 _ (captured_positive Z hw unitG cap xr).1
  have ax := pr _ _ xX
  exact keep _ _ _ ((read _ _).mpr ⟨x,xr,ax⟩) ((law _ _ _ ax).mp xs)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

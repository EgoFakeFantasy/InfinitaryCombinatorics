import Formalizations.UniversalNull.FixedQuantiles

/-! Restriction to the two fixed sets gives inverse graphs, each of which preserves all Borel probabilities. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include hw ma mb in
theoremₛ restrict_map (pf : Push_d pairs w P P f μ ν) (con : Conull_d M P μ D) :
    ∃ h, Push_d pairs w P D h μ ν ∧ ∀ x y, ent x y h ↔ M.mem x D ∧ ent x y f := by
  obtainₛ h,ff,read := ⟪x ∈ D ↦ y ∈ P | entry_sat_l(x,y,f)⟫ using pairs
  case total =>
    intro x xd
    obtain ⟨y,_,xy⟩ := pf.1.2.2 _ ((conull_borel Z ma con).1 _ xd)
    exact ⟨y,xy⟩
  case unique => exact fun x _ y z => pf.1.1.2 x y z
  case bound => exact fun _ _ _ xy => pf.1.output_mem_of_pairMember xy
  refine ⟨h,⟨ff,?_⟩,read⟩
  intro X bx
  obtain ⟨Y,s,r,pre,ys,xr,sr⟩ := pf.2 _ bx
  obtain ⟨U,pre'⟩ := pre_exists Z D h X
  have cap : Cap_d M D Y U := by
    intro x
    constructor
    · intro xu
      obtain ⟨xd,y,yx,xy⟩ := (pre' _).mp xu
      exact ⟨xd,(lookup Z pf.1 pre ((read _ _).mp xy).2).mpr yx⟩
    rintro ⟨xd,xy⟩
    obtain ⟨_,y,yx,xv⟩ := (pre _).mp xy
    exact (pre' _).mpr ⟨xd,y,yx,(read _ _).mpr ⟨xd,xv⟩⟩
  obtain ⟨t,ut,ts⟩ := restrict_conull Z hw ma con ys cap
  have ht := price Z ma ut
  have hs := price Z ma ys
  have hr := price Z mb xr
  exact ⟨U,t,r,pre',ut,xr,transitive Z hw ht hs hr ts.1 sr.1,transitive Z hw hr hs ht sr.2 ts.2⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Isomorphism_d / isomorphism_m (w P μ ν D E f g) in M using I₀ :=
  ⟪Laws.conull_sat_l(P,μ,D) ∧ Laws.conull_sat_l(P,ν,E) ∧
    Laws.push_sat_l(w,P,D,f,μ,ν) ∧ Laws.push_sat_l(w,P,E,g,ν,μ) ∧
    ∀ x y, entry_sat_l(x,y,f) ↔ entry_sat_l(y,x,g)⟫

include hw py ma mb in
theoremₛ isomorphic : ∃ D E f g, Isomorphism_d pairs w P μ ν D E f g := by
  obtain ⟨C,cc⟩ := cuts Z w P
  obtain ⟨f,qf⟩ := quantile Z hw py ma mb cc
  obtain ⟨g,qg⟩ := quantile Z hw py mb ma cc
  have pf := quantile_push Z hw py ma mb cc qf
  have pg := quantile_push Z hw py mb ma cc qg
  obtain ⟨h,ph,oh,fg⟩ := return_map Z hw ma mb pf pg (quantile_order Z qf) (quantile_order Z qg)
  obtain ⟨k,pk,ok,gf⟩ := return_map Z hw mb ma pg pf (quantile_order Z qg) (quantile_order Z qf)
  obtain ⟨D,rd,d⟩ := fixed_points Z hw py ma cc ph oh
  obtain ⟨E,re,e⟩ := fixed_points Z hw py mb cc pk ok
  obtain ⟨u,pu,ru⟩ := restrict_map Z hw ma mb pf d
  obtain ⟨v,pv,rv⟩ := restrict_map Z hw mb ma pg e
  refine ⟨D,E,u,v,d,e,pu,pv,?_⟩
  intro x y
  rw [ru _ _,rv _ _]
  constructor
  · rintro ⟨xd,xy⟩
    have yp := pf.1.output_mem_of_pairMember xy
    obtain ⟨z,_,yz⟩ := pg.1.2.2 _ yp
    have eq := ph.1.1.2 _ _ _ (fg _ _ _ xy yz) ((rd _).mp xd).2
    subst z
    exact ⟨(re _).mpr ⟨yp,gf _ _ _ yz xy⟩,yz⟩
  rintro ⟨ye,yx⟩
  have xp := pg.1.output_mem_of_pairMember yx
  obtain ⟨z,_,xz⟩ := pf.1.2.2 _ xp
  have eq := pk.1.1.2 _ _ _ (gf _ _ _ yx xz) ((re _).mp ye).2
  subst z
  exact ⟨(rd _).mpr ⟨xp,fg _ _ _ xz yx⟩,xz⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws

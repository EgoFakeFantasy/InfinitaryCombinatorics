import Formalizations.UniversalNull.MatchBasic

/-! Both inequalities for the probability of a countable union use continuity from below, once in each model-internal law. -/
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

variable (M : Structure.{u}) in
set_predicate PreFamily_d / preFamily_m (D f F R) in M :=
  ⟪(∀ Y ∈ R, ∃ X ∈ F, pre_sat_l(D,f,X,Y)) ∧
    ∀ X ∈ F, ∃ Y ∈ R, pre_sat_l(D,f,X,Y)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)
variable (ff : fn f D P) (qf : Quantile_d pairs P C μ ν f)

theoremₛ pre_rising (rise : Rising_d M F) (fam : PreFamily_d M D f F R) : Rising_d M R := by
  obtain ⟨X,hx⟩ := rise.1
  obtain ⟨Y,hy,_⟩ := fam.2 _ hx
  refine ⟨⟨Y,hy⟩,?_⟩
  intro V hv W hw'
  obtain ⟨B,hb,b⟩ := fam.1 _ hv
  obtain ⟨C,hc,c⟩ := fam.1 _ hw'
  obtain ⟨T,ht,bt,ct⟩ := rise.2 _ hb _ hc
  obtain ⟨U,hu,u⟩ := fam.2 _ ht
  exact ⟨U,hu,pre_mono b u bt,pre_mono c u ct⟩

theoremₛ union_pre (fam : PreFamily_d M D f F R) (un : M.IsUnionOf U F) (pre : Pre_d M D f U V) :
    M.IsUnionOf V R := by
  intro x
  constructor
  · intro xv
    obtain ⟨xd,y,yu,xy⟩ := (pre _).mp xv
    obtain ⟨X,xf,yx⟩ := (un _).mp yu
    obtain ⟨Y,yr,cut⟩ := fam.2 _ xf
    exact ⟨Y,yr,(cut _).mpr ⟨xd,y,yx,xy⟩⟩
  rintro ⟨Y,yr,xy⟩
  obtain ⟨X,xf,cut⟩ := fam.1 _ yr
  exact pre_mono cut pre (fun _ h => (un _).mpr ⟨X,xf,h⟩) x xy

include hw ma mb in
theoremₛ match_rising (cnt : card F w) (rise : Rising_d M F) (un : M.IsUnionOf U F)
    (ok : ∀ X, M.mem X F → Match_d M D f μ ν X) : Match_d M D f μ ν U := by
  obtain ⟨R,size,fam⟩ := pre_family Z D f cnt
  have pf : PreFamily_d M D f F R := fam
  obtain ⟨V,pre⟩ := pre_exists Z D f U
  have vu := union_pre pf un pre
  obtain ⟨r,ur⟩ := mb.1 _ (borel_union Z cnt (fun X hx => by
    obtain ⟨_,_,_,_,_,xr,_⟩ := ok X hx
    exact borel Z mb xr) un)
  obtain ⟨s,vs⟩ := ma.1 _ (borel_union Z size (fun Y hy => by
    obtain ⟨X,xf,cut⟩ := pf.1 _ hy
    exact matched_pre Z ma (ok X xf) cut) vu)
  refine ⟨V,s,r,pre,vs,ur,continuous Z ma size (pre_rising rise pf) vu vs (price Z mb ur) ?_,
    continuous Z mb cnt rise un ur (price Z ma vs) ?_⟩
  · intro Y yr
    obtain ⟨X,xf,cut⟩ := pf.1 _ yr
    obtain ⟨W,i,j,c,wi,xj,eq⟩ := ok X xf
    have e := pre_unique Z cut c
    subst W
    exact ⟨i,wi,transitive Z hw (price Z ma wi) (price Z mb xj) (price Z mb ur) eq.1
      (mono Z hw mb xj ur (fun _ h => (un _).mpr ⟨X,xf,h⟩))⟩
  intro X xf
  obtain ⟨Y,i,j,c,yi,xj,eq⟩ := ok X xf
  have sub : M.MemberSubset X U := fun _ h => (un _).mpr ⟨X,xf,h⟩
  exact ⟨j,xj,transitive Z hw (price Z mb xj) (price Z ma yi) (price Z ma vs) eq.2
    (mono Z hw ma yi vs (pre_mono c pre sub))⟩

include hw ma mb ff in
theoremₛ match_diff (a : Match_d M D f μ ν X) (b : Match_d M D f μ ν Y)
    (sub : M.MemberSubset Y X) (cut : Minus_d M X Y T) : Match_d M D f μ ν T := by
  obtain ⟨U,r,i,ux,ur,xi,ri⟩ := a
  obtain ⟨V,s,j,vy,vs,yj,sj⟩ := b
  obtain ⟨W,wt⟩ := pre_exists Z D f T
  have diff := pre_diff Z ff ux vy wt cut
  obtain ⟨t,tw⟩ := ma.1 W (borel_minus Z hw (borel Z ma ur) (borel Z ma vs) diff)
  obtain ⟨k,kt⟩ := mb.1 T (borel_minus Z hw (borel Z mb xi) (borel Z mb yj) cut)
  have left := subtract Z ma ur vs tw (pre_mono vy ux sub) diff
  have right := subtract Z mb xi yj kt sub cut
  exact ⟨W,t,k,wt,tw,kt,
    cancel_mass Z hw (price Z ma vs) (price Z ma tw) (price Z ma ur)
      (price Z mb yj) (price Z mb kt) (price Z mb xi) left right sj.2 ri.1,
    cancel_mass Z hw (price Z mb yj) (price Z mb kt) (price Z mb xi)
      (price Z ma vs) (price Z ma tw) (price Z ma ur) right left sj.1 ri.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws

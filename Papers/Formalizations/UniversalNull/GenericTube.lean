import Formalizations.UniversalNull.RandomRectCover
import Formalizations.UniversalNull.FactorPoint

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
open Forest RandomInput
variable (ord : Cond_order_d M d V d) (names : FactorNames_d M d V A F t)
    (step : Two_step_d M d V d p A F U C K) (dst : Cond_order_d M C K C)
    (ck : Check_d M p w L) {Ψ : M.Domain → Prop} (gen : Generic_d M C K C Ψ)

include Z hw py ord names step dst ck gen in
theoremₛ generic_tube (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hn : M.mem n w) :
    ∃ x q s Y l a, Ψ x ∧ KPair_d M x q s ∧ Check_d M p Y l ∧
      Rect_d M d V A L l q s ∧ M.mem a P ∧ Tube_d M P n a Y := by
  obtainₛ B,powB := ⟪𝒫(P)⟫
  obtainₛ I,pieces := ⟪Y ∈ B | ∃ a ∈ P, CantorMass.tube_sat_l(P,n,a,Y)⟫
  have cover a (ha : M.mem a P) : ∃ X, M.mem X I ∧ M.mem a X := by
    obtain_dep ⟨X,tube⟩ := CantorMass.tube Z P n a
    exact ⟨X,(pieces _).mpr ⟨(powB _).mpr (clopen_tube hn tube).1,a,ha,tube⟩,
      (tube _).mpr ⟨ha,agree_self _ _⟩⟩
  have dec X (hx : M.mem X I) : Decided_d M P X n := by
    obtain_dep ⟨_,a,_,tube⟩ := (pieces X).mp hx
    exact fun y hy z hz yz => (tube z).mpr ⟨hz,link ((tube y).mp hy).2 yz⟩
  obtainₛ D,law := ⟪x ∈ C | ∃ q s, kpair_sat_l(x,q,s) ∧ ∃ Y ∈ I, ∃ l,
    check_sat_l(p,Y,l) ∧ rect_sat_l(d,V,A,L,l,q,s)⟫ using pairs
  obtain_dep ⟨b,gb⟩ := gen.inhabited
  have dense : Dense_d M C K C (fun x => M.mem x D) b := by
    intro x hx
    obtain_dep ⟨q,s,xq,sw,hq,_⟩ := (step.conditions x).mp hx.1
    obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
    have gp := g.upward q p gq step.base hq.2.2
    obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf g gp
    have ez := preserves_zfc_l ord Z g
    obtain_dep ⟨D',va⟩ := name_value_l (R := V) (z := d) (U := Ω) names.1
    obtain_dep ⟨V',vf⟩ := name_value_l (R := V) (z := d) (U := Ω) names.2.1
    obtain_dep ⟨P',vt⟩ := name_value_l (R := V) (z := d) (U := Ω) names.2.2.1
    obtain_dep ⟨s',vs⟩ := name_value_l (R := V) (z := d) (U := Ω)
      (show Name_d M d s from ⟨U,sw,step.closed⟩)
    have fact := read_random Z ord names g hq.1 gq va vf vt
    have cond := (two_step_fiber_l ord zf g step gp va s').mpr ⟨x,q,s,hx.1,gq,xq,vs⟩
    have copy := fact
    obtain_dep ⟨ω,hω,random,_⟩ := copy
    have law' := checked_law Z ez ι inj full hw py
    have eq := ez.1.eq_of_same_members ω (ι w) (fun y => ⟨hω.2 _ law'.1.1 y,law'.1.2 _ hω.1 y⟩)
    subst ω
    have dense := (law'.2 P' random.2.1.1).1
    obtain_dep ⟨Y,hy,v',below,inside⟩ := pick_piece Z ez ι inj full hw py hn cover dec fact cond
      (fun a ha => dense.2 a (((random.1 _).mp cond).1.1 _ ha))
    obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf step.base Y
    obtain_dep ⟨y,r,h,yx,yr,ok⟩ := realize_rect Z ord g step dst hx.1 xq gq va vf
      (chk w L ck) (chk Y l cl) vs below inside
    exact ⟨y,yx,(law _).mpr ⟨yx.1,r,h,yr,Y,hy,l,cl,ok⟩⟩
  obtain_dep ⟨x,gx,xd⟩ := gen.meets b gb D dense
  obtain_dep ⟨_,q,s,xq,Y,hy,l,cl,ok⟩ := (law _).mp xd
  obtain_dep ⟨_,a,ha,tube⟩ := (pieces _).mp hy
  exact ⟨x,q,s,Y,l,a,gx,xq,cl,ok,ha,tube⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

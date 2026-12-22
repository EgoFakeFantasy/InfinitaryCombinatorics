import Formalizations.UniversalNull.SampleDensity
import Formalizations.UniversalNull.RandomBinary

/-! An open event of the two-step completion gives a regular event
in the actual second forcing. Use a ground dense set of base conditions
to choose a lift or an incompatible witness. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "leB" => Below_d M B R B
variable {A' T' P' s' t' u' v' : (Ext).Domain}
   (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
   (vp : Qval_d M B R B Ω t P')
   (gb : Ω b) (hy : M.mem Y D)

def InFiber (M : Structure.{u}) (Z : M.Models ZFC) (B R : M.Domain)
    (Ω : M.Domain → Prop) (Y : M.Domain) (s' : (extension_l M (ZFC.models_zf_l Z) B R B Ω).Domain) :
    Prop := ∃ x p s, M.mem x Y ∧ Ω p ∧ KPair_d M x p s ∧ Qval_d M B R B Ω s s'

local_alias "hit" => InFiber M Z B R Ω Y
local_alias "cmp" => Cmp_d (Ext) A' T' A'
include ord step big reg gen va vt hy

theoremₛ no_fiber_overlap (hx : M.mem x C) (xp : KPair_d M x p s) (gp : Ω p)
    (vs : Qval_d M B R B Ω s s') (no : AvoidsEvent_d M S Y x)
    (ht : hit t') : ¬ cmp s' t' := by
  obtain_dep ⟨y,q,u,yy,gq,yq,vu⟩ := ht
  have op := (reg.1 Y).mp hy
  rintro ⟨v,vs',vt'⟩
  obtain_dep ⟨d,_,_,_,_,_,dx,dy⟩ := two_step_common_l ord zf gen step big va vt hx (op.1 y yy).1
    xp yq gp gq vs vu vs'.1 vs'.2.2 vt'
  exact no d (op.2.1 y d (op.1 y yy).1 dy yy) dx.2.2

include gb in
theoremₛ fiber_regular (hs : (Ext).mem s' A')
    (test : ∀ v, (Ext).mem v A' → Entry_d (Ext) v s' T' → ∃ u, hit u ∧ cmp v u) :
    hit s' := by
  obtain_dep ⟨x,p,s,hx,gp,xp,vs⟩ := (two_step_fiber_l ord zf gen step gb va s').mp hs
  obtainₛ I,cut := ⟪r ∈ B | (∃ y ∈ Y, kpair_sat_l(y,r,s)) ∨
    ∃ y ∈ C, ∃ t, kpair_sat_l(y,r,t) ∧ entry_sat_l(y,x,S) ∧ avoidsEvent_sat_l(S,Y,y)⟫
  obtain_dep ⟨r,gr,hr⟩ := gen.meets p gp I (by
    intro q qp
    obtain_dep ⟨u,uq,ux⟩ := two_step_lift_l ord zf step big (qval_name_l vt) hx xp qp
    by_cases uy : M.mem u Y
    · exact ⟨q,⟨qp.1,qp.2.1,ord.refl q qp.1⟩,(cut q).mpr ⟨qp.1,.inl ⟨u,uy,uq⟩⟩⟩
    obtain_dep ⟨y,yu,avoid⟩ := gap_below Z reg hy ux.1 uy
    obtain_dep ⟨l,t,yl,_⟩ := (step.conditions y).mp yu.1
    have lq := ((two_step_le_l step yu.1 ux.1 yl uq).mp yu.2.2).1
    exact ⟨l,lq,(cut l).mpr ⟨lq.1,.inr ⟨y,yu.1,t,yl,(below_trans_l big hx yu ux).2.2,avoid⟩⟩⟩)
  rcases ((cut r).mp hr).2 with ⟨y,yy,yr⟩|⟨y,hy',u,yr,yx,avoid⟩
  · exact ⟨y,r,s,yy,gr,yr,vs⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yr).mp hy').1,step.closed⟩
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := B) (U := Ω) nu
  have hv := (two_step_fiber_l ord zf gen step gb va v).mpr ⟨y,r,u,hy',gr,yr,vv⟩
  have rel := ((two_step_le_l step hy' hx yr xp).mp yx).2
  have below := (rel_force_truth_l ord zf gen vv vs vt).mp ⟨r,gr,rel⟩
  obtain_dep ⟨a,ha,ok⟩ := test v hv below
  exact (no_fiber_overlap Z ord step big reg gen va vt hy hy' yr gr vv avoid ha ok).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

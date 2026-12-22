import Formalizations.UniversalNull.KeySeries
import Formalizations.UniversalNull.ForceFill

/-! Choose a lower bound before extending the forest condition to
process its terminal words. -/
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
    (ord : Cond_order_d M B R B) (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B
variable (ι : M.Domain → (Ext Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C)

variable (M : Structure.{u}) in
set_predicate MassAt_d / massAt_m (B R b w k h d s) in M :=
  ⟪∃ W K H, check_sat_l(b,w,W) ∧ check_sat_l(b,k,K) ∧ check_sat_l(b,h,H) ∧
    force_closed_read_l[⟨keyMass_m,keyMass_m_freeClosed⟩] (rowₛ[W,K,H,s],B,R,B,d,B)⟫

include Z ord hb gen chk in
theoremₛ mass_truth {s' : (Ext Ω).Domain} (vs : Qval_d M B R B Ω s s') :
    (∃ d, Ω d ∧ MassAt_d M B R b w k h d s) ↔
      KeyMass_d (pairing (preserves_zfc_l ord Z gen)) (ι w) (ι k) (ι h) s' := by
  have law W K H (cw : Check_d M b w W) (ck : Check_d M b k K) (ch : Check_d M b h H) :=
    let ρ : Env M 4 := ⟨Surface.sp_cons W (Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons s (Fin.elim0)))),fun _ => B⟩
    let ξ : Env (Ext Ω) 4 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι k) (Surface.sp_cons (ι h) (Surface.sp_cons s' (Fin.elim0)))),fun _ => s'⟩
    have vs' : ∀ i, Qval_d M B R B Ω (ρ.bound i) (ξ.bound i) :=
      Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ch) (Fin.cases vs (fun i => i.elim0))))
    (forcing_closed_truth_l zf ord gen keyMass_m keyMass_m_freeClosed ρ ξ vs').trans
      (keyMass_sat_l (pairing (preserves_zfc_l ord Z gen)) (preserves_zfc_l ord Z gen).1 ξ)
  constructor
  · rintro ⟨d,gd,W,K,H,cw,ck,ch,v⟩
    exact (law W K H cw ck ch).mp ⟨d,gd,v⟩
  intro mass
  obtain_dep ⟨W,cw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨K,ck,_⟩ := zf_check_l M zf hb k
  obtain_dep ⟨H,ch,_⟩ := zf_check_l M zf hb h
  obtain_dep ⟨d,gd,v⟩ := (law W K H cw ck ch).mpr mass
  exact ⟨d,gd,W,K,H,cw,ck,ch,v⟩

include Z ord gen hw py names in
theoremₛ read_full_random (inj : Function.Injective ι)
    (all : ∀ q v, (Ext Ω).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hp : M.mem p B) (gp : Ω p) {A' T' P' : (Ext Ω).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
    (vp : Qval_d M B R B Ω t P') :
    Full_d (pairing (preserves_zfc_l ord Z gen)) (ι w) P' A' T' := by
  obtain_dep ⟨w',hw',full,_⟩ := read_random Z ord names gen hp gp va vt vp
  have ez := preserves_zfc_l ord Z gen
  have nat := (checked_law Z ez ι inj all hw py).1
  have eq := ez.1.eq_of_same_members w' (ι w) (fun x => ⟨hw'.2 _ nat.1 x,nat.2 _ hw'.1 x⟩)
  exact eq ▸ full

include Z enum onto ord hw py names step in
theoremₛ decide_mass (hx : M.mem x C) (xp : KPair_d M x p s) :
    ∃ q d k h, M.mem q B ∧ M.mem d B ∧ M.mem k w ∧ M.mem h w ∧
      ent q p R ∧ ent q d R ∧ MassAt_d M B R b w k h d s := by
  obtain ⟨hs,hp,_⟩ := (two_step_mem_l step xp).mp hx
  obtain_dep ⟨Ω,g,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := g.upward p b gp step.base hp.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,hs,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have rand := read_full_random Z ord g e hw py names inj all hp.1 gp va vt vp
  have hs' := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
  obtain_dep ⟨k',h',hk',hh',mass⟩ := key_mass ez (checked_law Z ez e inj all hw py).1 rand hs'
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  obtain_dep ⟨h,hh,rfl⟩ := (all w h').mp hh'
  obtain_dep ⟨d,gd,forced⟩ := (mass_truth Z ord step.base g e check vs).mpr mass
  obtain_dep ⟨q,gq,qp,qd⟩ := g.directed p d gp gd
  exact ⟨q,d,k,h,(g.proper q gq).1,(g.proper d gd).1,hk,hh,qp,qd,forced⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

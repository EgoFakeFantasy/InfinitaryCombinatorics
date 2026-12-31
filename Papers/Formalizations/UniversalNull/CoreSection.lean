import Formalizations.UniversalNull.CoreTable
import Formalizations.UniversalNull.SectionDensity

/-! The section of the ground occurrence value is exactly the random
event represented by the union of the reinterpreted closed cores. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))

include ord step gen vt gb va inj all chk hw py book vp rand ck cl tab random nat in
theoremₛ below_occurrence (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P N X a)
    (core : Cores_d (Ext) (ι w) P' (ι L) (ι X) X')
    (rep : Represents_d tar (ι w) P' A' X' Y')
    (occ : ent a x G) (dx : Below_d M C S C d x) (du : KPair_d M d r u)
    (gr : Ω r) (vu : Qval_d M B R B Ω u u') : (Ext).mem u' Y' := by
  obtain_dep ⟨_,xc,p,s,Q,j,xp,mq,qa,cq,rect⟩ := (tab _ _).mp occ
  obtain ⟨rp,rel⟩ := (two_step_le_l step dx.1 xc du xp).mp dx.2.2
  have gp := gen.upward r p gr ((two_step_mem_l step xp).mp xc).2.1.1 rp.2.2
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp xc).1,step.closed⟩
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  obtain_dep ⟨Q',qc,yq⟩ := (core_rect_truth Z ord gen (chk _ _ ck) vp (chk _ _ cl)
    (chk _ _ cq) vy).mp ⟨p,gp,rect⟩
  have sub := (represents_order Z hw rand mq qa xa).mp (fun _ h => h)
  have qx := core_almost Z ez ι inj all hw py nat random.2.1.1 book qc core mx sub
  have ua := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨d,r,u,dx.1,gr,du,vu⟩
  have ya := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,xp,vy⟩
  have le := (rel_force_truth_l ord zf gen vu vy vt).mp ⟨r,gr,rel⟩
  have uy := (random.2.1.2.2.2.1 _ ua _ ya).mp le
  exact (rep _).mpr ⟨ua,almost_trans ez nat random.2.1.1 (almost_incl ez nat P' uy)
    (almost_trans ez nat random.2.1.1 yq qx)⟩

include ord step big reg gen va vt gb inj all chk hw py book vp rand ck cl tab ff map random nat in
theoremₛ core_section (ay : ent a Y h) (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P N X a)
    (core : Cores_d (Ext) (ι w) P' (ι L) (ι X) X')
    (rep : Represents_d tar (ι w) P' A' X' Y') :
    ∀ s, (Ext).mem s Y' ↔ hit Y s := by
  have hy := ff.output_mem_of_pairMember ay
  have e := ((map _ _).mp ay).2
  obtainₛ U,cut := ⟪d ∈ C | ∃ v ∈ C, entry_sat_l(a,v,G) ∧ entry_sat_l(d,v,S)⟫
  have dense : ∀ x, M.mem x Y → Dense_d M C S C (fun v => M.mem v U) x := by
    intro x xy y yx
    obtain_dep ⟨d,dy,u⟩ := ((e _).mp xy).2 y yx
    exact ⟨d,dy,(cut _).mpr ⟨dy.1,u⟩⟩
  have op := (reg.1 _).mp hy
  have op' := represents_open ez nat random (core_meas Z ez ι inj all hw py nat random.2.1.1 book core mx) rep
  intro s'
  refine ⟨core_hit Z ord step big gen va vt gb ι chk vp ck cl tab map ay mx xa core rep,?_⟩
  rintro ⟨x,p,s,xy,gp,xp,vs⟩
  have xc := (op.1 _ xy).1
  have sa := (two_step_fiber_l ord zf gen step gb va _).mpr ⟨x,p,s,xc,gp,xp,vs⟩
  apply op'.2.2 s' sa (proper ez sa)
  intro t ts
  obtain_dep ⟨j,q,u,jq,gq,vu,jx,_⟩ := two_step_common_l ord zf gen step big va vt
    xc xc xp xp gp gp vs vs ts.1 ts.2.2 ts.2.2
  have ty : hit Y t := ⟨j,q,u,op.2.1 _ _ xc jx xy,gq,jq,vu⟩
  obtain_dep ⟨v,bt,d,r,l',du,gr,dr,vl⟩ := section_dense Z ord step big gen va vt gb ty
    (fun _ h => (op.1 _ h).1) dense
  obtain_dep ⟨dc,y,_,occ,dy⟩ := (cut _).mp du
  exact ⟨v,bt,below_occurrence Z ord step gen va vt gb ι inj all chk hw py book vp rand ck cl tab random nat
    mx xa core rep occ ⟨dc,proper Z dc,dy⟩ dr gr vl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

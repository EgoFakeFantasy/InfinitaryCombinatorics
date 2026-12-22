import Formalizations.UniversalNull.SectionMap

/-! Ground dense refinements survive below a section. Intersections are
computed by taking a common representative of the same second coordinate. -/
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

include ord step big gen va vt gb in
theoremₛ section_dense (hs : hit Y s') (sub : M.MemberSubset Y C)
    (dense : ∀ x, M.mem x Y → Dense_d M C S C (fun v => M.mem v U) x) :
    ∃ v, Below_d (Ext) A' T' A' v s' ∧ hit U v := by
  obtain_dep ⟨x,p,s,xy,gp,xp,vs⟩ := hs
  have hx := sub _ xy
  obtainₛ I,cut := ⟪r ∈ B | ∃ d ∈ U, d ∈ C ∧ entry_sat_l(d,x,S) ∧ ∃ a, kpair_sat_l(d,r,a)⟫
  obtain_dep ⟨r,gr,ri⟩ := gen.meets p gp I (by
    intro q qp
    obtain_dep ⟨y,yq,yx⟩ := two_step_lift_l ord zf step big (qval_name_l vt) hx xp qp
    obtain_dep ⟨d,dy,du⟩ := dense x xy y yx
    obtain_dep ⟨r,a,dr,_⟩ := (step.conditions d).mp dy.1
    have rq := ((two_step_le_l step dy.1 yx.1 dr yq).mp dy.2.2).1
    exact ⟨r,rq,
      (cut _).mpr ⟨rq.1,d,du,dy.1,(below_trans_l big hx dy yx).2.2,a,dr⟩⟩)
  obtain_dep ⟨_,d,du,dc,dx,a,dr⟩ := (cut _).mp ri
  have na : Name_d M B a := ⟨W,((two_step_mem_l step dr).mp dc).1,step.closed⟩
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := B) (U := Ω) na
  have hv := (two_step_fiber_l ord zf gen step gb va v).mpr ⟨d,r,a,dc,gr,dr,vv⟩
  have rel := ((two_step_le_l step dc hx dr xp).mp dx).2
  exact ⟨v,⟨hv,proper ez hv,(rel_force_truth_l ord zf gen vv vs vt).mp ⟨r,gr,rel⟩⟩,d,r,a,du,gr,dr,vv⟩

include ord step big reg alg gen va vt oa ro ba in
theoremₛ section_meet (hx : M.mem X D) (hy : M.mem Y D)
    (cx : ∀ s, (Ext).mem s X' ↔ hit X s) (cy : ∀ s, (Ext).mem s Y' ↔ hit Y s)
    (hx' : (Ext).mem X' K') (hy' : (Ext).mem Y' K') {L' : (Ext).Domain}
    (cl : ∀ s, (Ext).mem s L' ↔ hit L s)
    (meet : BooleanZF.Meet_d pairs D V X Y L) : BooleanZF.Meet_d tar K' H' X' Y' L' := by
  obtain_dep ⟨d,m⟩ := ba.meet _ _ hx' hy'
  suffices d = L' from this ▸ m
  apply (ez).1.eq_of_same_members
  intro s
  rw [ropen_meet_values_l (ZFC.models_zf_l ez) ro.1 ro.2.2 ba.toBoolean_d hx' hy' m,cl]
  have inter := ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d hx hy meet
  constructor
  · rintro ⟨sx,sy⟩
    have sa := (((ro.1 _).mp hx').1 _ sx).1
    obtain_dep ⟨x,p,u,xx,gp,xp,vu⟩ := (cx _).mp sx
    obtain_dep ⟨y,q,v,yy,gq,yq,vv⟩ := (cy _).mp sy
    have ax := (reg.1 _).mp hx
    have ay := (reg.1 _).mp hy
    have xc := (ax.1 _ xx).1
    have yc := (ay.1 _ yy).1
    obtain_dep ⟨j,r,h,jr,gr,value,jx,jy⟩ := two_step_common_l ord zf gen step big va vt
      xc yc xp yq gp gq vu vv sa (oa.refl _ sa) (oa.refl _ sa)
    exact ⟨j,r,h,(inter j).mpr ⟨ax.2.1 _ _ xc jx xx,ay.2.1 _ _ yc jy yy⟩,gr,jr,value⟩
  rintro ⟨x,p,u,xl,gp,xp,vu⟩
  obtain ⟨xx,xy⟩ := (inter x).mp xl
  exact ⟨(cx _).mpr ⟨x,p,u,xx,gp,xp,vu⟩,(cy _).mpr ⟨x,p,u,xy,gp,xp,vu⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

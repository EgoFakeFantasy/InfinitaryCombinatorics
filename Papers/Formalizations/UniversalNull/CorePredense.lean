import Formalizations.UniversalNull.CoreOrder
import Formalizations.UniversalNull.TreeTransfer

/-! Every predense family of old random events stays predense after an arbitrary prefix. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing RandomInput Prefix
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
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)

include ord step big reg gen va vt gb inj all chk hw py book vp rand old ck cl tab ff map random nat in
theoremₛ misses_closed (hd : M.mem d C) (dp : KPair_d M d p s) (gp : Ω p)
    (vs : Qval_d M B R B Ω s s') (ax : ent a x h) (no : AvoidsEvent_d M S x d)
    (ta : M.mem U a) (closed : Closed_d M w P U) :
    ∃ W', Null_d tar (ι w) P' W' ∧ ∀ y, (Ext).mem y s' →
      InTree_d (Ext) (ι w) (ι U) y → (Ext).mem y W' := by
  obtain ⟨X,mx,xa⟩ := open_represents Z hw rand ((old.1 _).mp (ff.input_mem_of_pairMember ax))
  obtain_dep ⟨X',cx⟩ := cores ez (ι w) P' (ι L) (ι X)
  obtain_dep ⟨U',cu⟩ := cores ez (ι w) P' (ι L) (ι U)
  have py' := random.2.1.1
  have mu := core_meas Z ez ι inj all hw py nat py' book cu (measurable_closed Z hw rand closed)
  have ux := core_almost Z ez ι inj all hw py nat py' book cu cx mx.1 ((xa _).mp ta).2
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨d,p,s,hd,gp,dp,vs⟩
  have ms := ((random.1 _).mp hs).1
  have nz : (Ext).Models ZFC := ez
  obtainₛ W',cut := ⟪y ∈ s' | y ∈ U'⟫
  refine ⟨W',?_,fun y ys tr => (cut _).mpr ⟨ys,(cu _).mpr
    ⟨ms.1 _ ys,ι U,(member).mpr ((book _).mpr closed),fun _ h => h,tr⟩⟩⟩
  apply Classical.byContradiction
  intro nw
  have ha := (random.1 _).mpr ⟨measurable_inter ez nat py' ms mu cut,nw⟩
  have le := (random.2.1.2.2.2.1 _ ha _ hs).mpr (fun y hy => ((cut _).mp hy).1)
  have inc : (Ext).MemberSubset W' U' := fun y hy => ((cut _).mp hy).2
  have wh := (core_view Z ord step big reg gen va vt gb ι inj all chk hw py book vp rand ck cl
    tab ff map random nat ax mx.1 xa cx W').mpr
    ⟨ha,almost_trans ez nat py' (almost_incl ez nat P' inc) ux⟩
  exact no_fiber_overlap Z ord step big reg gen va vt (ff.output_mem_of_pairMember ax) hd dp gp vs
    no wh ⟨W',⟨ha,Insertion.proper ez ha,le⟩,random.2.2.1.refl _ ha⟩

include ord step big reg hw py names book rand old ck cl tab ff map onto in
theoremₛ core_predense (sub : M.MemberSubset E I)
    (dense : ∀ s, M.mem s N → ∃ t, Below_d M N O N t s ∧ ∃ a, M.mem a E ∧ M.mem t a)
    (hd : M.mem d C) :
    ∃ y, Below_d M C S C y d ∧ ∃ a x, M.mem a E ∧ ent a x h ∧ M.mem y x := by
  apply Classical.byContradiction
  intro none
  obtainₛ J₀,cut := ⟪r ∈ N | ∃ a ∈ E, r ∈ a⟫
  obtain_dep ⟨p,s,dp,sw,hp,_⟩ := (step.conditions d).mp hd
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := gen.upward _ _ gp step.base hp.2.2
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  have nz := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have hs := (two_step_fiber_l ord zf gen step gb va s').mpr ⟨d,p,s,hd,gp,dp,vs⟩
  have random := Prefix.read_full_random Z ord gen e hw py names inj full step.base gb va vt vp
  have nat := (checked_law Z nz e inj full hw py).1
  apply ((random.1 _).mp hs).2
  refine trees_cover Z hw py rand nz e inj full nat random.2.1.1 (I := J₀) ?_ ?_
    ((random.1 _).mp hs).1.1 ?_
  · intro r hr
    obtain ⟨t,le,mt⟩ := dense r hr
    exact ⟨t,le,(cut _).mpr ⟨le.1,mt⟩⟩
  · intro r hr t le
    obtain ⟨rn,a,ae,ra⟩ := (cut _).mp hr
    exact (cut _).mpr ⟨le.1,a,ae,((old.1 _).mp (sub _ ae)).2.1 _ _ rn le ra⟩
  intro U uj closed
  obtain ⟨_,a,ae,ua⟩ := (cut _).mp uj
  obtain_dep ⟨x,hx,ax⟩ := ff.2.2 a (sub _ ae)
  have no : AvoidsEvent_d M S x d := by
    intro y yx yd
    have yc := (((reg.1 _).mp hx).1 _ yx).1
    exact none ⟨y,⟨yc,Insertion.proper Z yc,yd⟩,a,x,ae,ax,yx⟩
  exact misses_closed Z ord step big reg gen va vt gb e inj full chk hw py book vp rand old ck cl
    tab ff map random nat hd dp gp vs ax no ua closed

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

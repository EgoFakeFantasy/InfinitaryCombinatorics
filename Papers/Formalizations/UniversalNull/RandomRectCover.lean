import Formalizations.UniversalNull.RandomRectTruth

/-! Uniform-depth covers yield dense families of actual rectangles.
The generic used to find the refinement is eliminated before taking
the regular-open value. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal


include Z in
theoremₛ refine_rect (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (ord : Cond_order_d M B R B)
    (names : FactorNames_d M B R A T t) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (ck : Check_d M b w k) (cu : Check_d M b U u)
    (hn : M.mem n w) (cover : ∀ a, M.mem a U → ∃ X, M.mem X I ∧ M.mem a X)
    (dec : ∀ X, M.mem X I → Decided_d M P X n)
    (hx : M.mem x C) (xp : KPair_d M x p s) (ok : Rect_d M B R A k u p s)
    (yx : Below_d M C S C y x) :
    ∃ X l, M.mem X I ∧ Check_d M b X l ∧
      ∃ d r a, Below_d M C S C d y ∧ KPair_d M d r a ∧ Rect_d M B R A k l r a := by
  obtain_dep ⟨q,h,yq,hW,hq,_⟩ := (step.conditions y).mp yx.1
  obtain ⟨qp,rel⟩ := (two_step_le_l step yx.1 hx yq xp).mp yx.2.2
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto qp.1 qp.2.1
  have gb := gen.upward q b gq step.base hq.2.2
  have gp := gen.upward q p gq ((two_step_mem_l step xp).mp hx).2.1.1 qp.2.2
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen gb
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nh : Name_d M B h := ⟨W,hW,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  obtain_dep ⟨h',vh⟩ := name_value_l (R := R) (z := B) (U := Ω) nh
  have fact := read_random Z ord names gen qp.1 gq va vt vp
  have good := (rect_truth Z ord gen va (chk w k ck) (chk U u cu) vs).mp ⟨p,gp,ok⟩
  have cond := (two_step_fiber_l ord zf gen step gb va h').mpr ⟨y,q,h,yx.1,gq,yq,vh⟩
  have le := (rel_force_truth_l ord zf gen vh vs vt).mp ⟨q,gq,rel⟩
  have fact' := fact
  obtain_dep ⟨_,_,random,_⟩ := fact'
  have sub := (random.2.1.2.2.2.1 h' cond s' good.1).mp le
  obtain_dep ⟨X,hi,v',below,inside⟩ := pick_piece Z ez ι inj full hw py hn cover dec fact cond
    (fun x hx => good.2 x (sub x hx))
  obtain_dep ⟨l,cl,_,_⟩ := zf_check_l M zf step.base X
  exact ⟨X,l,hi,cl,realize_rect Z ord gen step big yx.1 yq gq va vt (chk w k ck)
    (chk X l cl) vh below inside⟩

include Z in
theoremₛ event_cover (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (ord : Cond_order_d M B R B)
    (names : FactorNames_d M B R A T t) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (ck : Check_d M b w k) (cu : Check_d M b U u)
    (reg : Forest.Regular_d M C S D V z) (value : Event_d M B R A C D k u E)
    (fin : Finite_d pairs w I) (cl : ∀ X, M.mem X I → Clopen_d M w P X)
    (cover : ∀ a, M.mem a U → ∃ X, M.mem X I ∧ M.mem a X)
    (hy : M.mem Y D)
    (upper : ∀ X l L, M.mem X I → Check_d M b X l → Event_d M B R A C D k l L → ent L Y V) :
    ent E Y V := by
  obtain_dep ⟨n,hn,dec⟩ := decide_family Z hw fin cl
  refine (reg.2.2 E Y).mpr ⟨value.1,hy,value.2.2 Y hy ?_⟩
  intro x hx p s xp ok
  apply ((reg.1 Y).mp hy).2.2 x hx (proper Z hx)
  intro y yx
  obtain_dep ⟨X,l,hi,check,d,r,a,dy,dr,hit⟩ :=
    refine_rect Z enum onto hw py ord names step big ck cu hn cover dec hx xp ok yx
  obtain_dep ⟨L,ev⟩ := event_exists Z B R A k l reg
  exact ⟨d,dy,((reg.2.2 L Y).mp (upper X l L hi check ev)).2.2 d (ev.2.1 d dy.1 r a dr hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

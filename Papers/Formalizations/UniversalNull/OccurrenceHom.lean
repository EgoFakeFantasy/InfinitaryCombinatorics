import Formalizations.UniversalNull.OccurrenceName

/-! The library's complete homomorphism of generic names, taken at the
top condition, has precisely the desired codomain. Hitting each label
also reflects inclusion of regular open sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
variable (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ t, M.mem t T → ent t b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (occ : Occurrences_d M T R C S H)

include src dst hc high reg alg in
theoremₛ induced_hom (power : M.IsPowerSetOf W T) (gn : Gn_d C S C c T R T W t c)
    (sm : Regular_d M T R A L z) (left : BooleanZF.Cba_d pairs A L z) :
    ∃ F, BooleanZF.Cbh_d pairs A L z B V z F ∧
      ∀ U Y, ent U Y F ↔ M.mem U A ∧ Bv_hit_d C S C c t U Y := by
  obtain_dep ⟨_,F,_,f0,graph⟩ := bv_hit_graph_l zf C S C c t A
  have ff : fn F A B := by
    refine ⟨f0.1,f0.2.1,?_⟩
    intro U hu
    obtain_dep ⟨Y,_,uy⟩ := f0.2.2 U hu
    exact ⟨Y,(reg.1 Y).mpr (((graph U Y).mp uy).2.regular_l zf dst hc gn.1),uy⟩
  have nh : Nh_d zf C S C c c T R T W t A L z C B V z F := by
    refine ⟨dst,src,hc,⟨hc,properC hc⟩,dst.refl c hc,power,gn,sm.1,sm.2.1,sm.2.2,left,
      full_open Z C S,hc,?_,?_,reg.2.1,?_,alg,ff,?_⟩
    · exact fun U op cu p hp => op.2.1 c p hc ⟨hp,properC hp,high p hp⟩ cu
    · exact fun X => (reg.1 X).trans ⟨fun op => ⟨op,fun p hp => (op.1 p hp).1⟩,And.left⟩
    · exact fun X Y hx hy => (reg.2.2 X Y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
    intro U Y uy
    have op := (reg.1 Y).mp (ff.output_mem_of_pairMember uy)
    exact ⟨Y,((graph U Y).mp uy).2,fun p => ⟨fun h => ⟨h,(op.1 p h).1⟩,And.left⟩⟩
  exact ⟨F,nh.complete_l zf,graph⟩

include Z dst hc high in
theoremₛ truth_of_occurrence (dom : ∀ p x, ent p x H → M.mem p T)
    (name : Birth.RuleName_d M c T C H t) (nt : Name_d M C t)
    (hit : Bv_hit_d C S C c t U Y) {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω) :
    (∃ x, Ω x ∧ M.mem x Y) ↔ ∃ p, M.mem p U ∧ ∃ y, Ω y ∧ ent p y H := by
  obtain_dep ⟨x,gx⟩ := gen.inhabited
  have gc := gen.upward x c gx hc (high x (gen.proper x gx).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l dst zf gen gc
  obtain_dep ⟨G,vg⟩ := name_value_l (R := S) (z := C) (U := Ω) nt
  have active := Birth.active_of_domain Z dst gen gc e chk dom name vg
  refine (hit.value_l zf dst gen gc vg e all chk).trans ?_
  apply exists_congr
  intro p
  refine and_congr_right fun _ => (active (e p)).trans ?_
  constructor
  · rintro ⟨q,y,qy,gy,eq⟩
    exact ⟨y,gy,inj eq ▸ qy⟩
  rintro ⟨y,gy,py⟩
  exact ⟨p,y,py,gy,rfl⟩

include Z dst hc high occ in
theoremₛ reflect_inclusion (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dom : ∀ p x, ent p x H → M.mem p T)
    (name : Birth.RuleName_d M c T C H t) (nt : Name_d M C t)
    (op : Ropen_d T R T U) (op' : Ropen_d T R T W)
    (hit : Bv_hit_d C S C c t U X) (hit' : Bv_hit_d C S C c t W Y)
    (sub : M.MemberSubset X Y) : M.MemberSubset U W := by
  intro p pu
  have hp := (op.1 p pu).1
  apply op'.2.2 p hp (properC hp)
  intro q qp
  have qu := op.2.1 p q hp qp pu
  obtain_dep ⟨x,hx,qx⟩ := occ.1 q qp.1
  obtain_dep ⟨Ω,gen,gx⟩ := internal_generic_l dst enum onto hx (properC hx)
  obtain_dep ⟨y,gy,yx⟩ := (truth_of_occurrence Z dst hc high dom name nt hit gen).mpr
    ⟨q,qu,x,gx,qx⟩
  obtain_dep ⟨r,rw,v,gv,rv⟩ := (truth_of_occurrence Z dst hc high dom name nt hit' gen).mp
    ⟨y,gy,sub y yx⟩
  obtain_dep ⟨a,ga,ax,av⟩ := gen.directed x v gx gv
  have ha := gen.proper a ga
  have hr := (op'.1 r rw).1
  obtain_dep ⟨s,sq,sr⟩ := occ.2.2.1 q qp.1 r hr x hx v (gen.proper v gv).1 qx rv
    ⟨a,⟨ha.1,ha.2,ax⟩,av⟩
  exact ⟨s,sq,op'.2.1 r s hr ⟨sq.1,sq.2.1,sr⟩ rw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

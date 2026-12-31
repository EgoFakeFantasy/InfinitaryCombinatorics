import Formalizations.UniversalNull.DiagonalRect
import Formalizations.UniversalNull.DiagonalTree

/-! After moving the names, the fibre pullback reads precisely the
inverse-image test. This equivalence holds at the original condition. -/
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

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
variable (hw : M.IsOmega w) (py : pow P w) (twin : Twin_d pairs w P f r)
    (cf : Check_d M b f d) (named : NamedSpatial_d M B R A T d H)
    (ck : Check_d M b w k) (cx : Check_d M b X i) (cy : Check_d M b Y j)
    (cl : Clopen_d M w P X) (pre : Pre_d M P f X Y)
include enum onto ord top names hw py twin cf named ck cx cy cl pre

theoremₛ spatial_rect (hb : M.mem b B) (hq : M.mem q B) (nv : Name_d M B v)
    (nu : Name_d M B u) (vu : Rel_force_d M B R B H q v u) :
    Rect_d M B R A k i q v ↔ Rect_d M B R A k j q u := by
  have nk := check_name_l M (check_range_l M zf) hb ck
  have ni := check_name_l M (check_range_l M zf) hb cx
  have nj := check_name_l M (check_range_l M zf) hb cy
  have law {Ω} (gen : Generic_d M B R B Ω) (gq : Ω q)
      {a x y m n l : (Ext Ω).Domain}
      (va : Qval_d M B R B Ω A a) (vx : Qval_d M B R B Ω v x) (vy : Qval_d M B R B Ω u y)
      (vm : Qval_d M B R B Ω k m) (vn : Qval_d M B R B Ω i n) (vl : Qval_d M B R B Ω j l) :
      InsideTree_d (Ext Ω) a m n x ↔ InsideTree_d (Ext Ω) a m l y := by
    obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen (gen.upward q b gq hb (top q hq))
    obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
    obtain_dep ⟨_,vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
    obtain_dep ⟨_,vh⟩ := name_value_l (R := R) (z := B) (U := Ω) named.2.1
    have act := spatial_value Z ord named gen va vt (chk f d cf) vh
    have fact := read_random Z ord names gen hq gq va vt vp
    have xy := (rel_force_truth_l ord zf gen vx vy vh).mp ⟨q,gq,vu⟩
    rw [qval_unique_l vm (chk w k ck),qval_unique_l vn (chk X i cx),qval_unique_l vl (chk Y j cy)]
    exact spatial_tree Z (preserves_zfc_l ord Z gen) ι inj full hw py twin cl pre fact act xy
  constructor
  · intro ok
    apply (rect_at Z enum onto ord hq names.1 nk nj nu).mpr
    intro Ω gen gq a m l y va vm vl vy
    obtain_dep ⟨_,vx⟩ := name_value_l (R := R) (z := B) (U := Ω) nv
    obtain_dep ⟨_,vn⟩ := name_value_l (R := R) (z := B) (U := Ω) ni
    exact (law gen gq va vx vy vm vn vl).mp ((rect_truth Z ord gen va vm vn vx).mp ⟨q,gq,ok⟩)
  intro ok
  apply (rect_at Z enum onto ord hq names.1 nk ni nv).mpr
  intro Ω gen gq a m n x va vm vn vx
  obtain_dep ⟨_,vy⟩ := name_value_l (R := R) (z := B) (U := Ω) nu
  obtain_dep ⟨_,vl⟩ := name_value_l (R := R) (z := B) (U := Ω) nj
  exact (law gen gq va vx vy vm vn vl).mpr ((rect_truth Z ord gen va vm vl vy).mp ⟨q,gq,ok⟩)

theoremₛ match_rect (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (fixed : ent b b g)
    (xy : Match_d M B R C g H x y) (xp : KPair_d M x p s) (yq : KPair_d M y q u) :
    Rect_d M B R A k i p s ↔ Rect_d M B R A k j q u := by
  obtain_dep ⟨hx,hy,p',s₁,q',u₁,v,xp',yq',pq,sv,vu⟩ := xy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xp'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yq yq'
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yq).mp hy).1,step.closed⟩
  have nv := nmap_name_l M zf (fun a c e => (aut.domain a c e).2) sv
  exact (move_rect Z enum onto ord names aut fixed ck cx pq ns sv).trans
    (spatial_rect Z enum onto ord top names hw py twin cf named ck cx cy cl pre
      step.base (aut.domain p q pq).2 nv nu vu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

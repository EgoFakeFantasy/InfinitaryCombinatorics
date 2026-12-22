import Formalizations.UniversalNull.Amalgam
import SuccessorGeneric

/-! Pulling one generic back through the insertion, then recovering
both coordinate filters and their common restriction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => KPair_d M
variable {H R A S B J U T p q g r D V L W E K l f : M.Domain}
variable {G : M.Domain → Prop}

def projected (M : Structure.{u}) (U T p : M.Domain) (G : M.Domain → Prop) (i : M.Domain) :=
  M.mem i U ∧ ∃ h j, G h ∧ Entry_d M h j p ∧ Entry_d M j i T

theoremₛ project_generic (target : Cond_order_d M U T U)
    (proj : Projection_d pairs H R U T p) (gen : Generic_d M H R H G) :
    Generic_d M U T U (projected M U T p G) := by
  have ne {a b} (h : M.mem a b) : a ≠ b :=
    fun e => KP.mem_irrefl_d (ZF.modelsKP zf) b (e ▸ h)
  have lift i (hi : projected M U T p G i) h (hh : G h) :
      ∃ x j, G x ∧ ent x h R ∧ ent x j p ∧ ent j i T := by
    obtain_dep ⟨ui,y,k,gy,yk,ki⟩ := hi
    obtain_dep ⟨x,gx,xh,xy⟩ := gen.directed h y hh gy
    obtain_dep ⟨j,hj,xj⟩ := proj.1.2.2 x (gen.proper x gx).1
    exact ⟨x,j,gx,xh,xj,target.trans j k i hj (proj.1.output_mem_of_pairMember yk) ui
      (proj.2.2.1 x y j k xj yk xy) ki⟩
  refine ⟨fun _ h => ⟨h.1,ne h.1⟩,?_,?_,?_,?_⟩
  · obtain_dep ⟨x,gx⟩ := gen.inhabited
    obtain_dep ⟨i,hi,xi⟩ := proj.1.2.2 x (gen.proper x gx).1
    exact ⟨i,hi,x,i,gx,xi,target.refl i hi⟩
  · rintro i j ⟨hi,x,k,gx,xk,ki⟩ hj ij
    exact ⟨hj,x,k,gx,xk,target.trans k i j (proj.1.output_mem_of_pairMember xk) hi hj ki ij⟩
  · rintro i j gi ⟨hj,h,t,gh,ht,tj⟩
    obtain_dep ⟨x,k,gx,xh,xk,ki⟩ := lift i gi h gh
    have hk := proj.1.output_mem_of_pairMember xk
    exact ⟨k,⟨hk,x,k,gx,xk,target.refl k hk⟩,ki,
      target.trans k t j hk (proj.1.output_mem_of_pairMember ht) hj
        (proj.2.2.1 x h k t xk ht xh) tj⟩
  rintro i ⟨hi,h,t,gh,ht,ti⟩ D dense
  obtainₛ C,read := ⟪x ∈ H | ∃ j ∈ D, entry_sat_l(x,j,p)⟫
  obtain_dep ⟨x,gx,hx⟩ := gen.meets h gh C (by
    intro y hy
    obtain_dep ⟨j,hj,yj⟩ := proj.1.2.2 y hy.1
    have ji := target.trans j t i hj (proj.1.output_mem_of_pairMember ht) hi
      (proj.2.2.1 y h j t yj ht hy.2.2) ti
    obtain_dep ⟨k,hk,dk⟩ := dense j ⟨hj,ne hj,ji⟩
    obtain_dep ⟨w,hw,wy,wk⟩ := proj.2.2.2 y j yj k hk.1 hk.2.2
    exact ⟨w,⟨hw,ne hw,wy⟩,(read w).mpr ⟨hw,k,dk,wk⟩⟩)
  obtain_dep ⟨_,j,dj,xj⟩ := (read x).mp hx
  have hj := proj.1.output_mem_of_pairMember xj
  exact ⟨j,⟨hj,x,j,gx,xj,target.refl j hj⟩,dj⟩

theoremₛ second (left : Projection_d pairs B J U T g)
    (right : Projection_d pairs A S U T q) (grid : Grid_d M B J A S g q L W) :
    ∃ l, Projection_d pairs L W A S l ∧ ∀ x a, ent x a l ↔ M.mem x L ∧ ∃ b, kp x b a := by
  obtainₛ l,fn,read := ⟪x ∈ L ↦ a ∈ A | ∃ b, kpair_sat_l(x,b,a)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨b,_,a,_,e,_⟩ := (grid.1 x).mp hx
    exact ⟨a,b,e⟩
  case unique =>
    rintro x _ b c ⟨_,e⟩ ⟨_,d⟩
    exact (kpair_injective_l M e d).2
  case bound =>
    rintro x a hx ⟨b,e⟩
    obtain_dep ⟨_,_,c,hc,d,_⟩ := (grid.1 x).mp hx
    exact (kpair_injective_l M d e).2 ▸ hc
  refine ⟨l,⟨fn,?_,?_,?_⟩,read⟩
  · intro a ha
    obtain_dep ⟨u,hu,au⟩ := right.1.2.2 a ha
    obtain_dep ⟨b,hb,bu⟩ := left.2.1 u hu
    obtain_dep ⟨x,e⟩ := (pairs).total b a
    have hx := (grid.1 x).mpr ⟨b,hb,a,ha,e,u,bu,au⟩
    exact ⟨x,hx,(read x a).mpr ⟨hx,b,e⟩⟩
  · intro x y a c xa yc xy
    obtain_dep ⟨_,_,e⟩ := (read x a).mp xa
    obtain_dep ⟨_,_,d⟩ := (read y c).mp yc
    exact ((coord e d).mp ((grid.2 x y).mp xy).2.2).2
  intro x a xa c hc ca
  obtain_dep ⟨hx,_,e⟩ := (read x a).mp xa
  obtain_dep ⟨b,_,i,_,d,u,bu,iu⟩ := (grid.1 x).mp hx
  have eq := (kpair_injective_l M e d).2
  subst i
  obtain_dep ⟨v,hv,cv⟩ := right.1.2.2 c hc
  obtain_dep ⟨t,ht,tb,tv⟩ := left.2.2.2 b u bu v hv (right.2.2.1 _ _ _ _ cv iu ca)
  obtain_dep ⟨y,m⟩ := (pairs).total t c
  have hy := (grid.1 y).mpr ⟨t,ht,c,hc,m,v,tv,cv⟩
  exact ⟨y,hy,(grid.2 y x).mpr ⟨hy,hx,(coord m d).mpr ⟨tb,ca⟩⟩,
    (read y c).mpr ⟨hy,t,m⟩⟩

theoremₛ through_two (target : Cond_order_d M U T U)
    (mid : Cond_order_d M B J B)
    (top : Projection_d pairs H R B J p) (base : Projection_d pairs B J U T g)
    (comp : ∀ h u, ent h u r ↔ ∃ b, ent h b p ∧ ent b u g) :
    projected M U T g (projected M B J p G) = projected M U T r G := by
  funext u
  apply propext
  constructor
  · rintro ⟨hu,b,v,⟨_,x,c,gx,xc,cb⟩,bv,vu⟩
    obtain_dep ⟨t,ht,ct⟩ := base.1.2.2 c (top.1.output_mem_of_pairMember xc)
    exact ⟨hu,x,t,gx,(comp x t).mpr ⟨c,xc,ct⟩,
      target.trans t v u ht (base.1.output_mem_of_pairMember bv) hu
        (base.2.2.1 c b t v ct bv cb) vu⟩
  rintro ⟨hu,x,t,gx,xt,tu⟩
  obtain_dep ⟨b,xb,bt⟩ := (comp x t).mp xt
  have hb := top.1.output_mem_of_pairMember xb
  exact ⟨hu,b,t,⟨hb,x,b,gx,xb,mid.refl b hb⟩,bt,tu⟩

/-- The two coordinate generics determine the entire rectangular filter.
The order on the input points is not required to be antisymmetric. -/
theoremₛ recover (oh : Cond_order_d M H R H) (oa : Cond_order_d M A S A)
    (ou : Cond_order_d M U T U) (left : Projection_d pairs H R U T p)
    (right : Projection_d pairs A S U T q)
    (grid : Grid_d M H R A S p q D V) (gen : Generic_d M D V D G) :
    ∃ X Y, Generic_d M H R H X ∧ Generic_d M A S A Y ∧
      Generic_d M U T U (projected M U T p X) ∧
      projected M U T p X = projected M U T q Y ∧
      ∀ x h a, M.mem x D → kp x h a → (G x ↔ X h ∧ Y a) := by
  obtain_dep ⟨l,pl,readL⟩ := first Z left right grid
  obtain_dep ⟨s,ps,readS⟩ := second Z left right grid
  have gl := project_generic Z oh pl gen
  have gs := project_generic Z oa ps gen
  refine ⟨_,_,gl,gs,project_generic Z ou left gl,?_,?_⟩
  · obtain_dep ⟨r,_,comp⟩ := compose Z pl left
    have comp' x u : ent x u r ↔ ∃ a, ent x a s ∧ ent a u q := by
      rw [comp]
      constructor
      · rintro ⟨h,xh,hu⟩
        obtain_dep ⟨hx,_,e⟩ := (readL x h).mp xh
        obtain_dep ⟨b,_,a,_,d,v,bv,av⟩ := (grid.1 x).mp hx
        have eq := (kpair_injective_l M e d).1
        subst b
        have uv := left.1.1.2 h u v hu bv
        subst v
        exact ⟨a,(readS x a).mpr ⟨hx,h,d⟩,av⟩
      rintro ⟨a,xa,au⟩
      obtain_dep ⟨hx,_,e⟩ := (readS x a).mp xa
      obtain_dep ⟨h,_,b,_,d,v,hv,bv⟩ := (grid.1 x).mp hx
      have eq := (kpair_injective_l M e d).2
      subst b
      have uv := right.1.1.2 a u v au bv
      subst v
      exact ⟨h,(readL x h).mpr ⟨hx,a,d⟩,hv⟩
    exact (through_two Z ou oh pl left comp).trans (through_two Z ou oa ps right comp').symm
  intro x h a hx e
  constructor
  · intro gx
    have xh := (readL x h).mpr ⟨hx,a,e⟩
    have xa := (readS x a).mpr ⟨hx,h,e⟩
    have hh := pl.1.output_mem_of_pairMember xh
    have ha := ps.1.output_mem_of_pairMember xa
    exact ⟨⟨hh,x,h,gx,xh,oh.refl h hh⟩,⟨ha,x,a,gx,xa,oa.refl a ha⟩⟩
  rintro ⟨⟨hh,y,b,gy,yb,bh⟩,⟨ha,t,c,gt,tc,ca⟩⟩
  obtain_dep ⟨v,gv,vy,vt⟩ := gen.directed y t gy gt
  have hv := (gen.proper v gv).1
  obtain_dep ⟨i,hi,j,hj,d,_⟩ := (grid.1 v).mp hv
  have vi := (readL v i).mpr ⟨hv,j,d⟩
  have vj := (readS v j).mpr ⟨hv,i,d⟩
  exact gen.upward v x gv hx ((grid.2 v x).mpr ⟨hv,hx,(coord d e).mpr
    ⟨oh.trans i b h hi (pl.1.output_mem_of_pairMember yb) hh (pl.2.2.1 v y i b vi yb vy) bh,
     oa.trans j c a hj (ps.1.output_mem_of_pairMember tc) ha (ps.2.2.1 v t j c vj tc vt) ca⟩⟩)

/-- A generic for the nested presentation yields one coherent pair,
with membership checked on the flat presentation via the internal bijection. -/
theoremₛ insertion_generic (oh : Cond_order_d M H R H) (oa : Cond_order_d M A S A)
    (ou : Cond_order_d M U T U) (left : Projection_d pairs H R U T r)
    (right : Projection_d pairs A S U T q)
    (grid : Grid_d M H R A S r q D V) (nested : Cond_order_d M E K E)
    (iso : Iso_d pairs p D V E K f) (gen : Generic_d M E K E G) :
    ∃ X Y, Generic_d M H R H X ∧ Generic_d M A S A Y ∧
      Generic_d M U T U (projected M U T r X) ∧
      projected M U T r X = projected M U T q Y ∧
      ∀ x h a, M.mem x D → kp x h a → (Pull_generic_d M f G x ↔ X h ∧ Y a) :=
  recover Z oh oa ou left right grid
    (repr_generic Z (order Z grid oh oa) nested iso.1
      (fun x y u v xu yv => (iso.2.2 x y u v xu yv).symm) gen)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion

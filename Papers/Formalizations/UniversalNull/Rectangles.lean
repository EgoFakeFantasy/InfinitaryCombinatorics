import Formalizations.UniversalNull.Main

/-! Relative products on rectangles with equal projections. -/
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

section
variable (M : Structure.{u})
set_predicate Aligned_d / aligned_m (p q h a) in M :=
  ⟪∃ b, entry_sat_l(h,b,p) ∧ entry_sat_l(a,b,q)⟫

set_predicate Carrier_d / carrier_m (H A p q D) in M :=
  ⟪∀ x, x ∈ D ↔ ∃ h ∈ H, ∃ a ∈ A, kpair_sat_l(x,h,a) ∧ Aligned_d(p,q,h,a)⟫

set_predicate Coordinate_d / coordinate_m (R S x y) in M :=
  ⟪∃ h a k b, kpair_sat_l(x,h,a) ∧ kpair_sat_l(y,k,b) ∧
    entry_sat_l(h,k,R) ∧ entry_sat_l(a,b,S)⟫

set_predicate Grid_d / grid_m (H R A S p q D V) in M :=
  ⟪Carrier_d(H,A,p,q,D) ∧ ∀ x y, entry_sat_l(x,y,V) ↔
    x ∈ D ∧ y ∈ D ∧ Coordinate_d(R,S,x,y)⟫

set_predicate Refines_d / refines_m (H R A S U T p q D) in M :=
  ⟪∀ h ∈ H, ∀ a ∈ A, ∀ i j, entry_sat_l(h,i,p) → entry_sat_l(a,j,q) →
    ∀ u ∈ U, entry_sat_l(u,i,T) → entry_sat_l(u,j,T) →
    ∃ x ∈ D, ∃ k b, kpair_sat_l(x,k,b) ∧ entry_sat_l(k,h,R) ∧ entry_sat_l(b,a,S) ∧
      entry_sat_l(k,u,p) ∧ entry_sat_l(b,u,q)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Projection_d / projection_m (H R U T p) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p,H,U) ∧
    (∀ i ∈ U, ∃ h ∈ H, entry_sat_l(h,i,p)) ∧
    (∀ h k i j, entry_sat_l(h,i,p) → entry_sat_l(k,j,p) → entry_sat_l(h,k,R) →
      entry_sat_l(i,j,T)) ∧
    ∀ h i, entry_sat_l(h,i,p) → ∀ u ∈ U, entry_sat_l(u,i,T) →
      ∃ k ∈ H, entry_sat_l(k,h,R) ∧ entry_sat_l(k,u,p)⟫
end

variable {H R A S B J U T p q g r D V L W E K l f x y h a b i j k : M.Domain}

theoremₛ coord (e : kp x h a) (d : kp y k b) :
    Coordinate_d M R S x y ↔ ent h k R ∧ ent a b S := by
  constructor
  · rintro ⟨_,_,_,_,m,n,le⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M d n
    exact le
  exact fun le => ⟨h,a,k,b,e,d,le⟩


include Z in
theoremₛ order (grid : Grid_d M H R A S p q D V)
    (left : Cond_order_d M H R H) (right : Cond_order_d M A S A) :
    Cond_order_d M D V D := by
  constructor
  · intro x hx
    obtain_dep ⟨h,hh,a,ha,e,_⟩ := (grid.1 x).mp hx
    exact (grid.2 x x).mpr ⟨hx,hx,(coord e e).mpr ⟨left.refl h hh,right.refl a ha⟩⟩
  · intro x y z hx hy hz xy yz
    obtain_dep ⟨h,hh,a,ha,e,_⟩ := (grid.1 x).mp hx
    obtain_dep ⟨k,hk,b,hb,d,_⟩ := (grid.1 y).mp hy
    obtain_dep ⟨i,hi,j,hj,t,_⟩ := (grid.1 z).mp hz
    obtain ⟨hk',ab⟩ := (coord e d).mp ((grid.2 x y).mp xy).2.2
    obtain ⟨ki,bj⟩ := (coord d t).mp ((grid.2 y z).mp yz).2.2
    exact (grid.2 x z).mpr ⟨hx,hz,(coord e t).mpr
      ⟨left.trans h k i hh hk hi hk' ki,right.trans a b j ha hb hj ab bj⟩⟩
  intro x _ bad
  exact (KP.mem_irrefl_d (ZF.modelsKP zf) D ((grid.2 x D).mp bad).2.1).elim

include Z in
theoremₛ make_grid (H R A S p q : M.Domain) : ∃ D V, Grid_d M H R A S p q D V := by
  obtainₛ C,prod := ⟪H × A⟫ using pairs
  obtainₛ D,spec := ⟪x ∈ C | ∃ h ∈ H, ∃ a ∈ A, kpair_sat_l(x,h,a) ∧ aligned_sat_l(p,q,h,a)⟫
  obtainₛ V,graph,read := ⟪x,y ∈ D | coordinate_sat_l(R,S,x,y)⟫ using pairs
  refine ⟨D,V,?_,read⟩
  intro x
  refine (spec x).trans ⟨And.right,?_⟩
  rintro ⟨h,hh,a,ha,e,d⟩
  exact ⟨(prod x).mpr ⟨h,hh,a,ha,e⟩,h,hh,a,ha,e,d⟩

theoremₛ refine_rectangle (left : Projection_d pairs H R U T p)
    (right : Projection_d pairs A S U T q) (car : Carrier_d M H A p q D) :
    Refines_d M H R A S U T p q D := by
  intro h _ a _ i j hi aj u hu ui uj
  obtain_dep ⟨k,hk,kh,ku⟩ := left.2.2.2 h i hi u hu ui
  obtain_dep ⟨b,hb,ba,bu⟩ := right.2.2.2 a j aj u hu uj
  obtain_dep ⟨x,e⟩ := (pairs).total k b
  exact ⟨x,(car x).mpr ⟨k,hk,b,hb,e,u,ku,bu⟩,k,b,e,kh,ba,ku,bu⟩

theoremₛ compose (left : Projection_d pairs H R B J p)
    (base : Projection_d pairs B J U T g) :
    ∃ r, Projection_d pairs H R U T r ∧
      ∀ h u, ent h u r ↔ ∃ b, ent h b p ∧ ent b u g := by
  obtainₛ r,fn,read := ⟪h ∈ H ↦ u ∈ U | ∃ b, entry_sat_l(h,b,p) ∧ entry_sat_l(b,u,g)⟫ using pairs
  case total =>
    intro h hh
    obtain_dep ⟨b,hb,e⟩ := left.1.2.2 h hh
    obtain_dep ⟨u,_,d⟩ := base.1.2.2 b hb
    exact ⟨u,b,e,d⟩
  case unique =>
    rintro h _ i j ⟨b,e,d⟩ ⟨c,t,v⟩
    have eq := left.1.1.2 h b c e t
    subst c
    exact base.1.1.2 b i j d v
  case bound =>
    rintro _ _ _ ⟨_,_,e⟩
    exact base.1.output_mem_of_pairMember e
  have law h u : ent h u r ↔ ∃ b, ent h b p ∧ ent b u g := by
    refine (read h u).trans ⟨And.right,?_⟩
    rintro ⟨b,e,d⟩
    exact ⟨left.1.input_mem_of_pairMember e,b,e,d⟩
  refine ⟨r,⟨fn,?_,?_,?_⟩,law⟩
  · intro i hi
    obtain_dep ⟨b,hb,bi⟩ := base.2.1 i hi
    obtain_dep ⟨h,hh,e⟩ := left.2.1 b hb
    exact ⟨h,hh,(law h i).mpr ⟨b,e,bi⟩⟩
  · intro h k i j hi kj hk
    obtain_dep ⟨b,hb,bi⟩ := (law h i).mp hi
    obtain_dep ⟨c,kc,cj⟩ := (law k j).mp kj
    exact base.2.2.1 b c i j bi cj (left.2.2.1 h k b c hb kc hk)
  intro h i hi u hu ui
  obtain_dep ⟨b,hb,bi⟩ := (law h i).mp hi
  obtain_dep ⟨c,hc,cb,cu⟩ := base.2.2.2 b i bi u hu ui
  obtain_dep ⟨k,hk,kh,kc⟩ := left.2.2.2 h b hb c hc cb
  exact ⟨k,hk,kh,(law k u).mpr ⟨c,kc,cu⟩⟩

theoremₛ first (left : Projection_d pairs B J U T g)
    (right : Projection_d pairs A S U T q) (grid : Grid_d M B J A S g q L W) :
    ∃ l, Projection_d pairs L W B J l ∧ ∀ x b, ent x b l ↔ M.mem x L ∧ ∃ a, kp x b a := by
  obtainₛ l,fn,read := ⟪x ∈ L ↦ b ∈ B | ∃ a, kpair_sat_l(x,b,a)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨b,_,a,_,e,_⟩ := (grid.1 x).mp hx
    exact ⟨b,a,e⟩
  case unique =>
    rintro x _ b c ⟨_,e⟩ ⟨_,d⟩
    exact (kpair_injective_l M e d).1
  case bound =>
    rintro x b hx ⟨a,e⟩
    obtain_dep ⟨c,hc,_,_,d,_⟩ := (grid.1 x).mp hx
    exact (kpair_injective_l M d e).1 ▸ hc
  refine ⟨l,⟨fn,?_,?_,?_⟩,read⟩
  · intro b hb
    obtain_dep ⟨u,hu,bu⟩ := left.1.2.2 b hb
    obtain_dep ⟨a,ha,au⟩ := right.2.1 u hu
    obtain_dep ⟨x,e⟩ := (pairs).total b a
    have hx := (grid.1 x).mpr ⟨b,hb,a,ha,e,u,bu,au⟩
    exact ⟨x,hx,(read x b).mpr ⟨hx,a,e⟩⟩
  · intro x y b c xb yc xy
    obtain_dep ⟨_,_,e⟩ := (read x b).mp xb
    obtain_dep ⟨_,_,d⟩ := (read y c).mp yc
    exact ((coord e d).mp ((grid.2 x y).mp xy).2.2).1
  intro x b xb c hc cb
  obtain_dep ⟨hx,_,e⟩ := (read x b).mp xb
  obtain_dep ⟨i,_,a,_,d,u,iu,au⟩ := (grid.1 x).mp hx
  obtain ⟨rfl,_⟩ := kpair_injective_l M e d
  obtain_dep ⟨v,hv,cv⟩ := left.1.2.2 c hc
  obtain_dep ⟨t,ht,ta,tv⟩ := right.2.2.2 a u au v hv (left.2.2.1 _ _ _ _ cv iu cb)
  obtain_dep ⟨y,m⟩ := (pairs).total c t
  have hy := (grid.1 y).mpr ⟨c,hc,t,ht,m,v,cv,tv⟩
  exact ⟨y,hy,(grid.2 y x).mpr ⟨hy,hx,(coord m d).mpr ⟨cb,ta⟩⟩,
    (read y c).mpr ⟨hy,t,m⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion

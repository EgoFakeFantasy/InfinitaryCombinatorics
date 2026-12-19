import MorassLift

/-! # A local test on old levels for extending a diagram

For each path and each earlier level ask for an old map following that
path at the given point and with range bounded by some path at its
target. No map to the new level occurs in this test.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Room_d / room_m (D h P) in M :=
  ⟪∀ p ∈ P, ∀ i x, rd_entry0_sat_l(i,x,p) →
    ∃ j ∈ h, ∃ q ∈ P, ∃ a z g, rd_entry0_sat_l(j,a,q) ∧ Shadow_d(D,p,q,j,z) ∧
      Map_d(D,i,j,g) ∧ rd_entry0_sat_l(x,z,g) ∧
      ∀ t b, rd_entry0_sat_l(t,b,g) → Same_d(b,a) ∨ b ∈ a⟫

structure Extension (Z : M.Models ZF) (D h P T w : M.Domain) : Prop
    extends Numbered Z D h P T w where
  room : Room_d D h P

namespace Extension
variable (ctx : Extension Z D h P T w)
include ctx

theoremₛ hit (ix : Rd_entry_d i x p) (py : Rd_entry_d p y T) :
    ∃ f, Gate_d D h P T w i f ∧ Rd_entry_d x y f := by
  obtain ⟨_,_,_,mq,_,_,_,ja,s,m,xz,l⟩ := ctx.room _ (ctx.member py) _ _ ix
  obtain ⟨f,v⟩ := ctx.read_map mq ja m l
  exact ⟨f,v.gate,v.val ctx.toNumbered ⟨_,p,xz,s,py⟩⟩

theoremₛ pair (r : Gate_d D h P T w i f) (s : Gate_d D h P T w i g) :
    ∃ k q a b, View_d D h P T w i f k q a ∧ View_d D h P T w i g k q b := by
  obtain ⟨_,_,_,v⟩ := r
  obtain ⟨_,_,_,u⟩ := s
  rcases ctx.cmp v.mq u.mq with e|l|l
  · obtain ⟨_,_,_,a,b⟩ := v.align u ctx.toNumbered (.inl e)
    exact ⟨_,_,_,_,a,b⟩
  · obtain ⟨_,_,_,a,b⟩ := v.align u ctx.toNumbered (.inr l)
    exact ⟨_,_,_,_,a,b⟩
  obtain ⟨_,_,_,b,a⟩ := u.align v ctx.toNumbered (.inr l)
  exact ⟨_,_,_,_,a,b⟩

theoremₛ joint (r : Gate_d D h P T w i f) (s : Gate_d D h P T w i g) :
    ∃ k, M.mem k h ∧ ∃ t a b, Gate_d D h P T w k t ∧ Map_d D i k a ∧ Map_d D i k b ∧
      Product_d a t f ∧ Product_d b t g := by
  obtain ⟨k,q,a,b,u,v⟩ := ctx.pair r s
  obtain ⟨_,kx⟩ := (ctx.path u.mq).get u.jh
  obtain ⟨_,qy⟩ := ctx.image u.mq
  obtain ⟨t,mt,xy⟩ := ctx.hit kx qy
  exact ⟨k,u.jh,t,a,b,mt,u.map,v.map,u.through ctx.toNumbered mt kx qy xy,
    v.through ctx.toNumbered mt kx qy xy⟩

end Extension

set_predicate Composite_d / composite_m (f g x z) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,z,g)⟫

theoremₛ composite (Z : M.Models ZF) (p : Fn0_d u v f) (q : Fn0_d v w g) :
    ∃ t, Fn0_d u w t ∧ Product_d f g t := by
  let I := pairs Z
  obtainₛ t, fn, read := ⟪x ∈ u ↦ z ∈ w | Composite_d(f,g,x,z)⟫ using I
  case total =>
    intro x xu
    obtain ⟨y,yv,xy⟩ := p.2.1 _ xu
    obtain ⟨z,_,yz⟩ := q.2.1 _ yv
    exact ⟨z,y,xy,yz⟩
  case unique =>
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    obtain rfl := Transitions.value_unique p a c
    exact Transitions.value_unique q b d
  case bound =>
    rintro _ _ _ ⟨_,_,a⟩
    exact (q.bound_l a).2
  exact ⟨t,fn0_of_function_l (ZF.modelsKP Z) fn,fun _ _ _ a b =>
    (read _ _).mpr ⟨(p.bound_l a).1,_,a,b⟩⟩

theoremₛ Gate_d.pre (r : Gate_d D h P T w j g) (ctx : Numbered Z D h P T w)
    (m : Map_d D i j f) : ∃ t, Gate_d D h P T w i t ∧ Product_d f g t := by
  obtain ⟨_,_,_,v⟩ := r
  have jh := ctx.down v.jh v.map.1
  obtain ⟨u,A,c⟩ := ctx.cell (ctx.down jh m.1)
  obtain ⟨_,_,b⟩ := ctx.cell jh
  have p := (ctx.arrow jh c b m).fn
  obtain ⟨t,fn,d⟩ := composite Z p (v.fn ctx b)
  obtain ⟨l,ml,e⟩ := ctx.compose v.jh m v.map
  refine ⟨t,⟨_,_,l,v.jh,v.mq,ml,⟨u,A,c,fn⟩,?_⟩,d⟩
  intro x z xz
  obtain ⟨_,yv,xy⟩ := p.2.1 _ (fn.bound_l xz).1
  obtain ⟨_,_,yz⟩ := (v.fn ctx b).2.1 _ yv
  obtain rfl := Transitions.value_unique fn xz (d _ _ _ xy yz)
  obtain ⟨_,_,a,s,pr⟩ := v.read yz
  exact ⟨_,_,e _ _ _ xy a,s,pr⟩

end InfinitaryCombinatorics.Jensen.Morass

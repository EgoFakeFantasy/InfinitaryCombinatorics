import MorassEnumeration

/-! # Maps entering a limit level

To read an old map at the new height, require its range to lie in a
closed prefix at the intermediate level. Replace each point of that
prefix by the rank of its unique continuation there.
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

set_predicate Seen_d / seen_m (D T q j g x y) in M :=
  ⟪∃ z p, rd_entry0_sat_l(x,z,g) ∧ Shadow_d(D,p,q,j,z) ∧ rd_entry0_sat_l(p,y,T)⟫

set_predicate View_d / view_m (D h P T w i f j q g) in M :=
  ⟪j ∈ h ∧ q ∈ P ∧ Map_d(D,i,j,g) ∧
    (∃ u A, Cell_d(D,i,u,A) ∧ fn0_sat_l(u,w,f)) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) → Seen_d(D,T,q,j,g,x,y)⟫

set_predicate Gate_d / gate_m (D h P T w i f) in M :=
  ⟪∃ j q g, View_d(D,h,P,T,w,i,f,j,q,g)⟫

theoremₛ View_d.gate (r : View_d D h P T w i f j q g) : Gate_d D h P T w i f :=
  ⟨j,q,g,r⟩

theoremₛ View_d.jh (r : View_d D h P T w i f j q g) : M.mem j h := r.1

theoremₛ View_d.mq (r : View_d D h P T w i f j q g) : M.mem q P := r.2.1

theoremₛ View_d.map (r : View_d D h P T w i f j q g) : Map_d D i j g := r.2.2.1

theoremₛ View_d.read (r : View_d D h P T w i f j q g)
    (xy : Rd_entry_d x y f) : Seen_d D T q j g x y := r.2.2.2.2 _ _ xy

theoremₛ View_d.fn (r : View_d D h P T w i f j q g) (ctx : Numbered Z D h P T w)
    (c : Cell_d D i u A) : Fn0_d u w f := by
  obtain ⟨_,_,b,t⟩ := r.2.2.2.1
  exact (ctx.diag.1.eq (ctx.down r.jh r.map.1) b c).1 ▸ t

theoremₛ Seen_d.unique (r : Seen_d D T q j g x y) (s : Seen_d D T q j g x b)
    (ctx : Numbered Z D h P T w) (jh : M.mem j h) (mq : M.mem q P)
    (m : Map_d D i j g) : y = b := by
  obtain ⟨_,_,e,a,u⟩ := r
  obtain ⟨_,_,d,c,v⟩ := s
  obtain rfl := ctx.value jh m e d
  obtain rfl := ctx.shadow_unique (ctx.path (ctx.member u)) (ctx.path (ctx.member v))
    (ctx.path mq) a c
  exact ctx.eq u v

theoremₛ View_d.val (r : View_d D h P T w i f j q g) (ctx : Numbered Z D h P T w)
    (s : Seen_d D T q j g x y) : Rd_entry_d x y f := by
  obtain ⟨_,_,c,l⟩ := r.2.2.2.1
  obtain ⟨_,_,e,_,_⟩ := show Seen_d D T q j g x y from s
  obtain ⟨_,_,a⟩ := l.2.1 x (ctx.point (ctx.down r.jh r.map.1) c (ctx.bounds r.jh r.map e).1)
  exact ((r.read a).unique s ctx r.jh r.mq r.map) ▸ a

theoremₛ Gate_d.arrow (r : Gate_d D h P T w i f) (ctx : Numbered Z D h P T w)
    (c : Cell_d D i u A) : Arrow_d u w f := by
  obtain ⟨j,q,g,t⟩ := r
  refine ⟨t.fn ctx c,?_⟩
  have ih := ctx.down t.jh t.map.1
  have rise {x y a b} (xy : Rd_entry_d x y f) (ab : Rd_entry_d a b f)
      (xa : M.mem x a) : M.mem y b := by
    obtain ⟨_,_,xz,s,v⟩ := t.read xy
    obtain ⟨_,_,al,d,e⟩ := t.read ab
    exact (ctx.order v e).mp (ctx.shadow_order (ctx.path (ctx.member v))
      (ctx.path (ctx.member e)) (ctx.path t.mq) s d ((ctx.strict t.jh t.map xz al).mp xa)).below
  intro x a y b xy ab
  refine ⟨rise xy ab,fun yb => ?_⟩
  have l := t.fn ctx c
  rcases (ctx.row ih c).1.compare_eq_l Z.1 (l.bound_l xy).1 (l.bound_l ab).1 with rfl|a|a
  · obtain rfl := Transitions.value_unique l xy ab
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ yb).elim
  · exact a
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.wo.mem (l.bound_l ab).2).transitive
    _ yb _ (rise ab xy a))).elim

theoremₛ Numbered.read_map (ctx : Numbered Z D h P T w) (mq : M.mem q P)
    (ja : Rd_entry_d j a q) (m : Map_d D i j g)
    (below : ∀ x z, Rd_entry_d x z g → z = a ∨ M.mem z a) :
    ∃ f, View_d D h P T w i f j q g := by
  let I := pairs Z
  have jh := (ctx.path mq).idx ja
  have ih := ctx.down jh m.1
  obtain ⟨u,A,c⟩ := ctx.cell ih
  obtainₛ f, fn, read := ⟪x ∈ u ↦ y ∈ w | Seen_d(D,T,q,j,g,x,y)⟫ using I
  case total =>
    intro x xu
    obtain ⟨z,xz⟩ := ctx.get jh m ⟨u,A,c,xu⟩
    obtain ⟨p,mp,s⟩ := ctx.trace mq ja (below _ _ xz)
    obtain ⟨y,py⟩ := ctx.image mp
    exact ⟨y,z,p,xz,s,py⟩
  case unique => exact fun _ _ _ _ s t => s.unique t ctx jh mq m
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,a⟩
    exact ctx.level a
  exact ⟨f,jh,mq,m,⟨u,A,c,fn0_of_function_l (ZF.modelsKP Z) fn⟩,
    fun _ _ e => ((read _ _).mp e).2⟩

end InfinitaryCombinatorics.Jensen.Morass

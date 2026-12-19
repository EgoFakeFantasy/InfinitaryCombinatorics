import MorassCriterion

/-! # Point maps in a diagram

An edge joins two points. A rectangle records two edges witnessed by
one and the same arrow. The latter condition is essential when passing
to a direct limit.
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

set_predicate Pt_d / pt_m (D i x) in M :=
  ⟪∃ u B, Cell_d(D,i,u,B) ∧ x ∈ u⟫

set_predicate Map_d / hasMap_m (D i j f) in M :=
  ⟪i ∈ j ∧ ∃ w A, Cell_d(D,j,w,A) ∧ rd_entry0_sat_l(i,f,A)⟫

set_predicate Edge_d / hasEdge_m (D i x j y) in M :=
  ⟪∃ f, Map_d(D,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate Rect_d / rect_m (D i x a j y b) in M :=
  ⟪∃ f, Map_d(D,i,j,f) ∧ rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(a,b,f)⟫

structure Stage (Z : M.Models ZF) (D h : M.Domain) : Prop where
  ord : M.IsOrdinal h
  diag : Diagram_d D h

namespace Stage
variable (ctx : Stage Z D h)
include ctx

theoremₛ down (jh : M.mem j h) (ij : M.mem i j) : M.mem i h :=
  ctx.ord.transitive _ jh _ ij

theoremₛ earlier (jh : M.mem j h) (ij : M.mem i j) (ti : M.mem t i) : M.mem t j :=
  (ctx.ord.mem jh).transitive _ ij _ ti

theoremₛ cell (ih : M.mem i h) : ∃ u A, Cell_d D i u A := ctx.diag.1.cell ih

theoremₛ row (jh : M.mem j h) (c : Cell_d D j w A) : Row_d D j w A := ctx.diag.row jh c

theoremₛ point (ih : M.mem i h) (c : Cell_d D i u A) (m : Pt_d D i x) : M.mem x u := by
  obtain ⟨_,_,a,b⟩ := m
  exact (ctx.diag.1.eq ih a c).1 ▸ b

theoremₛ entry (jh : M.mem j h) (c : Cell_d D j w A) (m : Map_d D i j f) :
    Rd_entry_d i f A := by
  obtain ⟨_,_,_,a,b⟩ := m
  exact (ctx.diag.1.eq jh a c).2 ▸ b

theoremₛ arrow (jh : M.mem j h) (c : Cell_d D i u B) (a : Cell_d D j w A)
    (p : Map_d D i j f) : Arrow_d u w f :=
  (ctx.row jh a).map p.1 c (ctx.entry jh a p)

theoremₛ compose (kh : M.mem k h) (p : Map_d D i j f) (q : Map_d D j k g) :
    ∃ t, Map_d D i k t ∧ Product_d f g t := by
  have jh := ctx.down kh q.1
  obtain ⟨_,_,a⟩ := ctx.cell kh
  obtain ⟨_,_,b⟩ := ctx.cell jh
  obtain ⟨t,l,m⟩ := ((ctx.row kh a).triangle p.1 q.1 b).1 _ _
    (ctx.entry jh b p) (ctx.entry kh a q)
  exact ⟨t,⟨ctx.earlier kh q.1 p.1,_,_,a,l⟩,m⟩

theoremₛ factor (kh : M.mem k h) (ij : M.mem i j) (jk : M.mem j k) (m : Map_d D i k f) :
    ∃ p q, Map_d D i j p ∧ Map_d D j k q ∧ Product_d p q f := by
  obtain ⟨_,_,a⟩ := ctx.cell kh
  obtain ⟨_,_,b⟩ := ctx.cell (ctx.down kh jk)
  obtain ⟨p,q,t,l,u⟩ := ((ctx.row kh a).triangle ij jk b).2 _ (ctx.entry kh a m)
  exact ⟨p,q,⟨ij,_,_,b,t⟩,⟨jk,_,_,a,l⟩,u⟩

theoremₛ agree (jh : M.mem j h) (mf : Map_d D i j f) (mg : Map_d D i j g)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) : Together_d f g x y := by
  obtain ⟨_,_,a⟩ := ctx.cell jh
  exact ctx.diag.agree Z ctx.ord jh a mf.1 (ctx.entry jh a mf) (ctx.entry jh a mg) xz yz

theoremₛ value (jh : M.mem j h) (mf : Map_d D i j f)
    (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z f) : y = z := by
  obtain ⟨_,_,a⟩ := ctx.cell jh
  obtain ⟨_,_,b⟩ := ctx.cell (ctx.down jh mf.1)
  exact (ctx.arrow jh b a mf).eq xy xz

theoremₛ bounds (jh : M.mem j h) (m : Map_d D i j f) (e : Rd_entry_d x y f) :
    Pt_d D i x ∧ Pt_d D j y := by
  obtain ⟨_,_,a⟩ := ctx.cell jh
  obtain ⟨_,_,b⟩ := ctx.cell (ctx.down jh m.1)
  obtain ⟨t,u⟩ := (ctx.arrow jh b a m).fn.bound_l e
  exact ⟨⟨_,_,b,t⟩,_,_,a,u⟩

theoremₛ get (jh : M.mem j h) (m : Map_d D i j f) (p : Pt_d D i x) :
    ∃ y, Rd_entry_d x y f := by
  obtain ⟨_,_,a⟩ := ctx.cell jh
  obtain ⟨_,_,b,z⟩ := p
  exact (ctx.arrow jh b a m).get z

theoremₛ strict (jh : M.mem j h) (m : Map_d D i j f)
    (e : Rd_entry_d x y f) (g : Rd_entry_d a b f) : M.mem x a ↔ M.mem y b := by
  obtain ⟨_,_,u⟩ := ctx.cell jh
  obtain ⟨_,_,v⟩ := ctx.cell (ctx.down jh m.1)
  exact (ctx.arrow jh v u m).strict e g

theoremₛ mid (kh : M.mem k h) (p : Map_d D i j f) (q : Map_d D j k g)
    (r : Map_d D i k t) (z : Product_d f g t) (e : Rd_entry_d x y t) :
    ∃ b, Rd_entry_d x b f ∧ Rd_entry_d b y g := by
  obtain ⟨b,v⟩ := ctx.get (ctx.down kh q.1) p (ctx.bounds kh r e).1
  obtain ⟨c,u⟩ := ctx.get kh q (ctx.bounds (ctx.down kh q.1) p v).2
  exact ⟨b,v,ctx.value kh r (z _ _ _ v u) e ▸ u⟩

end Stage

end InfinitaryCombinatorics.Jensen.Morass

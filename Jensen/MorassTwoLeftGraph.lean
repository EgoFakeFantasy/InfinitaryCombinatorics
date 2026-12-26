import MorassTwoUnits

/-! # An internal graph for a left branch

At the last row, the arrow component contains exactly the actual
products with the given lower arrow. This avoids selecting representatives
of a proper class of relation codes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate MoveLevel_d / morassTwoMoveLevel_m (a b i j) in M :=
  ⟪(i ∈ a ∧ Same_d(j,i)) ∨ (Same_d(i,a) ∧ Same_d(j,b))⟫

set_predicate MovePoint_d / morassTwoMovePoint_m (a e i x y) in M :=
  ⟪(i ∈ a ∧ Same_d(y,x)) ∨ (Same_d(i,a) ∧ rd_entry0_sat_l(x,y,e))⟫

set_predicate MoveImage_d / morassTwoMoveImage_m (D a b e i j p q) in M :=
  ⟪(j ∈ a ∧ Same_d(q,p)) ∨ (Same_d(j,a) ∧ Leg_d(D,i,b,q) ∧ Product_d(p,e,q))⟫

structure LeftGraph (D a b e m : M.Domain) : Prop where
  low : ∀ i, M.mem i a → ∀ u, Level_d m i u ↔ u = i
  top : ∀ u, Level_d m a u ↔ u = b
  point : ∀ i, M.mem i a → ∀ x, Label_d D i x → ∀ y, Point_d m i x y ↔ y = x
  last : ∀ x, Label_d D a x → ∀ y, Point_d m a x y ↔ Rd_entry_d x y e
  image : ∀ j, M.mem j a → ∀ i p, Leg_d D i j p → ∀ q, Image_d m i j p q ↔ q = p
  product : ∀ i p, Leg_d D i a p → ∀ q, Image_d m i a p q ↔ Leg_d D i b q ∧ Product_d p e q

theoremₛ Space.left_picture (bound : Space D H W K) (Z : M.Models ZF)
    (ord : M.IsOrdinal H) (a b e : M.Domain) :
    ∃ m, M.mem m K ∧ Picture D H W m (MoveLevel_d a b)
      (MovePoint_d a e) (MoveImage_d D a b e) := by
  let I := pairs Z
  obtainₛ L, gl, l := ⟪i, j ∈ W | MoveLevel_d(a,b,i,j)⟫ using I
  obtainₛ P, gp, p := ⟪z, y ∈ W | ∃ i x, kpair_sat_l(z,i,x) ∧ MovePoint_d(a,e,i,x,y)⟫ using I
  obtainₛ T, gt, t := ⟪z, r ∈ W | ∃ i j p, Rd_triple_d(z,i,j,p) ∧
    MoveImage_d(D,a,b,e,i,j,p,r)⟫ using I
  exact bound.plot Z ord _ _ _ ⟨L,gl.1,l⟩ ⟨P,gp.1,p⟩ ⟨T,gt.1,t⟩

theoremₛ Space.left_graph (bound : Space D H W K) (ctx : Stage Z D H)
    (bh : M.mem b H) (leg : Leg_d D a b e) : ∃ m, M.mem m K ∧ LeftGraph D a b e m := by
  obtain ⟨m,mk,r⟩ := bound.left_picture Z ctx.ord a b e
  have ah := ctx.down bh leg.1
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) a
  refine ⟨m,mk,?_,?_,?_,?_,?_,?_⟩
  · intro i ia u
    have ih := ctx.down ah ia
    apply (r.level _ _ ih).trans
    refine ⟨?_,fun eq => ⟨eq.symm ▸ bound.level _ ih,.inl ⟨ia,eq⟩⟩⟩
    rintro ⟨_,⟨_,eq⟩|⟨rfl,_⟩⟩
    · exact eq
    exact (ir ia).elim
  · intro u
    apply (r.level _ _ ah).trans
    refine ⟨?_,fun eq => ⟨eq.symm ▸ bound.level _ bh,.inr ⟨rfl,eq⟩⟩⟩
    rintro ⟨_,⟨h,_⟩|⟨_,eq⟩⟩
    · exact (ir h).elim
    exact eq
  · intro i ia x lab y
    apply (r.point _ _ _ (ctx.down ah ia) lab).trans
    refine ⟨?_,fun eq => ⟨eq.symm ▸ bound.label _ _ lab,.inl ⟨ia,eq⟩⟩⟩
    rintro ⟨_,⟨_,eq⟩|⟨rfl,_⟩⟩
    · exact eq
    exact (ir ia).elim
  · intro x lab y
    apply (r.point _ _ _ ah lab).trans
    refine ⟨?_,fun e' => ⟨bound.label _ _ (ctx.bounds bh (show Map_d D a b e from leg) e').2,
      .inr ⟨rfl,e'⟩⟩⟩
    rintro ⟨_,⟨h,_⟩|⟨_,eq⟩⟩
    · exact (ir h).elim
    exact eq
  · intro j ja i p ip q
    apply (r.image _ _ _ _ (ctx.down ah ja) ip).trans
    refine ⟨?_,fun eq => ⟨eq.symm ▸ bound.arrow _ _ _ ip,.inl ⟨ja,eq⟩⟩⟩
    rintro ⟨_,⟨_,eq⟩|⟨rfl,_⟩⟩
    · exact eq
    exact (ir ja).elim
  intro i p ip q
  apply (r.image _ _ _ _ ah ip).trans
  refine ⟨?_,fun s => ⟨bound.arrow _ _ _ s.1,.inr ⟨rfl,s⟩⟩⟩
  rintro ⟨_,⟨h,_⟩|⟨_,eq⟩⟩
  · exact (ir h).elim
  exact eq

end InfinitaryCombinatorics.Jensen.MorassTwo

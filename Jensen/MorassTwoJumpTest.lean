import MorassTwoCofinalJumps

/-! # The order test on old jumps

A record is selected by the triple (row, support, value). In particular,
subsets may distinguish supports. A later row is tested only when its
support increases or when both supports coincide with the endpoint.
All quantification is internal, including the subset being tested.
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


set_predicate SelectsJump_d / morassTwoSelectsJump_m (X i e u) in M :=
  ⟪∃ c, kpair_sat_l(c,i,e) ∧ rd_entry0_sat_l(c,u,X)⟫

set_predicate ChosenJump_d / morassTwoChosenJump_m (D U V H p z X i e u) in M :=
  ⟪GapRecord_d(D,U,V,H,p,z,i,e,u) ∧ SelectsJump_d(X,i,e,u)⟫

set_predicate SupportStep_d / morassTwoSupportStep_m (e b z) in M :=
  ⟪e ∈ b ∨ (Same_d(e,z) ∧ Same_d(b,z))⟫

set_predicate JumpMin_d / morassTwoJumpMin_m (D U V H p z) in M :=
  ⟪∀ X, (∃ i e u, ChosenJump_d(D,U,V,H,p,z,X,i,e,u)) →
    ∃ i e u, ChosenJump_d(D,U,V,H,p,z,X,i,e,u) ∧
      ∀ j b v, ChosenJump_d(D,U,V,H,p,z,X,j,b,v) → i ∈ j → SupportStep_d(e,b,z) →
        ∀ w, Rise_d(D,U,p,i,u,j,w) → ¬ (v ∈ w)⟫

set_predicate Jumps_d / morassTwoJumps_m (D U V H θ) in M :=
  ⟪∀ z ∈ θ, ∀ p, Ancestors_d(V,H,z,p) → JumpMin_d(D,U,V,H,p,z)⟫

theoremₛ ColumnMin_d.jumps (min : ColumnMin_d D U p) (ctx : Along Z D N U V H p) :
    JumpMin_d D U V H p z := by
  rintro X ⟨i,e,u,h⟩
  obtain ⟨Y,col⟩ := ctx.column_set
  obtainₛ A, read := ⟪r ∈ Y | ∃ i e u, ChosenJump_d(D,U,V,H,p,z,X,i,e,u) ∧
    rd_entry0_sat_l(i,u,r)⟫
  obtain ⟨r,cr,ir⟩ := ctx.column (h.1.site ctx)
  obtain ⟨s,sa,least⟩ := min A (fun _ m => (col _).mp ((read _).mp m).1)
    ⟨r,(read _).mpr ⟨(col _).mpr cr,i,e,u,h,ir⟩⟩
  obtain ⟨sy,j,b,v,h',js⟩ := (read _).mp sa
  have cs := (col _).mp sy
  refine ⟨j,b,v,h',?_⟩
  intro k c t jump _ _ w step tw
  obtain ⟨q,cq,kq⟩ := ctx.column (jump.1.site ctx)
  exact least q ((read _).mpr ⟨(col _).mpr cq,k,c,t,jump,kq⟩)
    ⟨k,t,w,kq,(cs.read js).mpr (ctx.after step),tw⟩

theoremₛ AllMin_d.jumps (min : AllMin_d D U V H θ) (ctx : LimitProjection Z D N U V H L θ) :
    Jumps_d D U V H θ := fun _ m _ ap => (min _ m _ ap).jumps (ctx.along ap)

namespace EndpointCut
variable (ctx : EndpointCut Z D N U V H L z p B)
include ctx

theoremₛ selection (t : M.Domain) :
    ∃ X, ∀ i e u, GapRecord_d D U V H p z i e u →
      (SelectsJump_d X i e u ↔ M.mem t i ∧ RowFloor_d B i u) := by
  let I := pairs Z
  obtain ⟨W,labels⟩ := path_bound Z D
  obtainₛ T, add := ⟪z ∪ {z}⟫
  obtainₛ P, prod := ⟪H × T⟫ using I
  obtainₛ A, union := ⟪P ∪ W⟫
  obtainₛ X, _rel, read := ⟪c, u ∈ A | ∃ i e, kpair_sat_l(c,i,e) ∧ t ∈ i ∧
    RowFloor_d(B,i,u)⟫ using I
  refine ⟨X,fun i e u r => ⟨?_,?_⟩⟩
  · rintro ⟨c,q,h⟩
    obtain ⟨_,_,_,_,q',h'⟩ := (read _ _).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M q q'
    exact h'
  intro floor
  obtain ⟨c,q⟩ := I.total i e
  have site := r.site ctx.toAlong
  have et := (add e).mpr ((r.support ctx.top ctx.hl).elim Or.inr Or.inl)
  have cp := (prod c).mpr ⟨i,ctx.site_idx site,e,et,q⟩
  obtain ⟨_,_,lab⟩ := site
  exact ⟨c,q,(read _ _).mpr ⟨(union _).mpr (.inl cp),(union _).mpr (.inr (labels _ _ lab)),
    i,e,q,floor⟩⟩

end EndpointCut

end InfinitaryCombinatorics.Jensen.MorassTwo

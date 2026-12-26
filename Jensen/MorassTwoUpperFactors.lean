import MorassTwoPointStep

/-! # First coordinates of upper products

A composite fixing the strict predecessors of x has both factors
fixing them. This also works when x is the endpoint of the first
source. All lower cells must belong to the given lower diagram.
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


structure UpperDiagram (Z : M.Models ZF) (D N U H : M.Domain) : Prop where
  low : Stage Z D N
  ord : M.IsOrdinal H
  stages : Stages_d D U H
  bound : NarrowLevels_d U H N

set_predicate PointStepsAt_d / morassTwoPointStepsAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A f x y, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) →
    Le_d(x,a) → FixLevels_d(x,f) → Level_d(f,x,y) → PointStep_d(D,f,x,y)⟫

namespace UpperDiagram
variable (ctx : UpperDiagram Z D N U H)
include ctx

theoremₛ spans : Spans_d D U H := ctx.stages.spans ctx.low ctx.ord ctx.bound

theoremₛ grow (jh : M.mem j H) (ij : M.mem i j) (ci : Cell_d U i a A) (cj : Cell_d U j b B) :
    M.mem a b := (ctx.spans _ jh _ ij _ _ _ _ ci cj).1

theoremₛ old (jh : M.mem j H) (ci : Cell_d U i a A) (l : Leg_d U i j f)
    (xa : M.mem x a) (ya : M.mem y a) (xy : Level_d f x y) :
    x = y ∧ FixesThrough_d D y f :=
  ctx.stages.old_levels ctx.low ctx.ord ctx.bound _ jh _ l.1 _ _ _ _ _ ci l xa ya xy

theoremₛ full_fixed (jh : M.mem j H) (ci : Cell_d U i a A) (l : Leg_d U i j f)
    (xa : Le_d x a) (fix : FixLevels_d x f) : FixedBelow_d D x f := by
  have oa := ctx.stages.ord (ctx.ord.transitive _ jh _ l.1) ci
  have all {u} (ux : M.mem u x) : FixesThrough_d D u f :=
    (ctx.old jh ci l (xa.below oa ux) (xa.below oa ux) (fix _ ux)).2
  exact ⟨fix,fun _ p _ => (all p).2.1 _ _ (.inl rfl),fun _ p _ _ => (all p).2.2 _ _ _ (.inl rfl)⟩

theoremₛ fixes_factors (kh : M.mem k H) (ci : Cell_d U i a A)
    (cj : Cell_d U j b B) (ck : Cell_d U k c C) (l : Leg_d U i j f)
    (r : Leg_d U j k g) (p : Leg_d U i k h) (prod : Vertical_d D a f g h)
    (xa : Le_d x a) (fix : FixLevels_d x h) : FixLevels_d x f ∧ FixLevels_d x g := by
  have jh := ctx.ord.transitive _ kh _ r.1
  have oa := ctx.stages.ord (ctx.ord.transitive _ jh _ l.1) ci
  have ob := ctx.stages.ord jh cj
  have ef := (ctx.stages.row jh cj).map ci l
  have row := ctx.stages.row kh ck
  have ab := ctx.grow jh l.1 ci cj
  have both (u) (ux : M.mem u x) : Level_d f u u ∧ Level_d g u u := by
    have ua := xa.below oa ux
    obtain ⟨d,_,m,n⟩ := prod.level ef (row.map cj r) (row.map ci p) (.inr ua) (fix _ ux)
    have eq := (ctx.old kh cj r (ef.lt ua m) (ob.transitive _ ab _ ua) n).1
    subst d
    exact ⟨m,n⟩
  exact ⟨fun _ u => (both _ u).1,fun _ u => (both _ u).2⟩

theoremₛ compose_step (kh : M.mem k H) (ci : Cell_d U i a A)
    (cj : Cell_d U j b B) (ck : Cell_d U k c C) (l : Leg_d U i j f)
    (r : Leg_d U j k g) (p : Leg_d U i k h) (prod : Vertical_d D a f g h)
    (xa : Le_d x a) (fix : FixLevels_d x h) (xy : Level_d h x y)
    (prev : PointStepsAt_d D U j)
    (last : M.SuccessorOf k j ∨ HitLevel_d b g x) : PointStep_d D h x y := by
  have jh := ctx.ord.transitive _ kh _ r.1
  have ob := ctx.stages.ord jh cj
  have ef := (ctx.stages.row jh cj).map ci l
  have row := ctx.stages.row kh ck
  have eg := row.map cj r
  have xb := xa.inside ob (ctx.grow jh l.1 ci cj)
  obtain ⟨z,zb,xz,zy⟩ := prod.level ef eg (row.map ci p) xa xy
  obtain ⟨w,_,xw,_⟩ := eg.fn.level (.inr xb)
  obtain ⟨u,v⟩ := ctx.fixes_factors kh ci cj ck l r p prod xa fix
  have a' := prev _ l.1 _ _ _ _ _ ci l xa u xz
  have zn := zb.inside ctx.low.ord (ctx.bound _ jh _ _ cj)
  have yn := (eg.le zb zy).inside ctx.low.ord (ctx.bound _ kh _ _ ck)
  refine a'.compose (w := w) ?_ prod eg ctx.low zn yn xa zb xz zy xw
  rcases last with s|⟨d,db,dx⟩
  · exact (row.step s cj).point_step Z ob row cj r (.inr xb) v xw
  obtain ⟨_,t⟩ := ctx.old kh cj r db xb dx
  exact .inl ⟨eg.level_eq (.inr xb) (t.1 _ (.inl rfl)) xw,fun _ => t.2.1 _ _ (.inl rfl)⟩

end UpperDiagram

end InfinitaryCombinatorics.Jensen.MorassTwo

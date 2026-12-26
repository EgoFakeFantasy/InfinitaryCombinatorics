import MorassTwoCarryLaws

/-! # Coding the right branch

Realize all three graphs on the single internal space used for
the left embeddings and products. The code keeps the entire lifted
graphs above the critical index, including their extra points.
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


structure RightGraph (D E H i t V τ m : M.Domain) : Prop where
  level : ∀ {j u}, M.mem j H → (Level_d m j u ↔ Rd_entry_d j u τ)
  point : ∀ {j x y}, M.mem j H → Pt_d E j x →
    (Point_d m j x y ↔ CarryPoint_d D i t V j x y)
  image : ∀ {j k f g}, M.mem k H → Map_d E j k f →
    (Image_d m j k f g ↔ CarryImage_d D E i t V τ j k f g)

namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ graph (bound : Space E K W L) :
    ∃ m, M.mem m L ∧ RightGraph D E H i t V τ m := by
  let I := pairs Z
  obtainₛ A, gl, lv := ⟪j, u ∈ W | rd_entry0_sat_l(j,u,τ)⟫ using I
  obtainₛ P, gp, pt := ⟪z, y ∈ W | ∃ j x, kpair_sat_l(z,j,x) ∧
    CarryPoint_d(D,i,t,V,j,x,y)⟫ using I
  obtainₛ T, gt, im := ⟪z, g ∈ W | ∃ j k f, Rd_triple_d(z,j,k,f) ∧
    CarryImage_d(D,E,i,t,V,τ,j,k,f,g)⟫ using I
  obtain ⟨m,ml,r⟩ := bound.plot Z ctx.idx.big (fun j u => Rd_entry_d j u τ)
    (CarryPoint_d D i t V) (CarryImage_d D E i t V τ) ⟨A,gl.1,lv⟩ ⟨P,gp.1,pt⟩ ⟨T,gt.1,im⟩
  refine ⟨m,ml,?_,?_,?_⟩
  · intro j u jh
    exact (r.level _ _ (ctx.old_index jh)).trans
      ⟨And.right,fun p => ⟨bound.level _ (ctx.idx.map.fn.bound_l p).2,p⟩⟩
  · intro j x y jh lab
    obtain ⟨_,l⟩ := ctx.idx.map.get jh
    exact (r.point _ _ _ (ctx.old_index jh) lab).trans
      ⟨And.right,fun p => ⟨bound.label _ _ (ctx.carry_label l lab p),p⟩⟩
  intro j k f g kh leg
  obtain ⟨_,p⟩ := ctx.idx.map.get (ctx.ins.down kh leg.1)
  obtain ⟨_,q⟩ := ctx.idx.map.get kh
  exact (r.image _ _ _ _ (ctx.old_index kh) leg).trans
    ⟨And.right,fun h => ⟨bound.arrow _ _ _ (ctx.image_leg p q h),h⟩⟩

theoremₛ functions (r : RightGraph D E H i t V τ m) : Functions_d E a b m := by
  refine ⟨?_,?_,?_⟩
  · intro j ja
    have jh := (Le_d.pred Z ctx.idx.left).mpr ja
    obtain ⟨u,p⟩ := ctx.idx.get ja
    exact ⟨u,ctx.idx.xb p,(r.level jh).mpr p,
      fun _ h => ctx.idx.map.eq ((r.level jh).mp h) p⟩
  · intro j u x ja p lab
    have jh := (Le_d.pred Z ctx.idx.left).mpr ja
    obtain ⟨y,q⟩ := ctx.carry jh lab
    exact ⟨y,ctx.carry_label ((r.level jh).mp p) lab q,(r.point jh lab).mpr q,
      fun _ h => ctx.carry_eq jh ((r.point jh lab).mp h) q⟩
  intro j k u v f ka p q leg
  have kh := (Le_d.pred Z ctx.idx.left).mpr ka
  obtain ⟨g,h⟩ := ctx.image kh leg
  exact ⟨g,ctx.image_leg ((r.level (ctx.ins.down kh leg.1)).mp p) ((r.level kh).mp q) h,
    (r.image kh leg).mpr h,fun _ l => ctx.image_eq kh leg ((r.image kh leg).mp l) h⟩

theoremₛ embedding (r : RightGraph D E H i t V τ m) : Embedding_d E a b m := by
  refine ⟨ctx.functions r,⟨(r.level ctx.ins.last).mpr ctx.idx.last,?_,?_,?_⟩,?_,?_⟩
  · intro j k u v jk ka p q
    have kh := (Le_d.pred Z ctx.idx.left).mpr ka
    exact (ctx.idx.map.strict ((r.level (ctx.ins.down kh jk)).mp p) ((r.level kh).mp q)).mp jk
  · intro j x y u v ja l s xy p q
    have jh := (Le_d.pred Z ctx.idx.left).mpr ja
    exact ctx.carry_strict jh ((r.point jh l).mp p) ((r.point jh s).mp q) xy
  · intro j z x y ja c p q
    have jh := ctx.old ja
    have lab : Pt_d E j x := by
      obtain ⟨_,_,_,_,_,_,cell,h,_⟩ := c
      exact ⟨_,_,cell,h⟩
    exact ctx.critical ja ((r.level jh).mp p) c ((r.point jh lab).mp q)
  · intro j k l f g h x y z la u v w pr mx my mz
    have lh := (Le_d.pred Z ctx.idx.left).mpr la
    exact ctx.horizontal lh u v pr ((r.image (ctx.ins.down lh v.1) u).mp mx)
      ((r.image lh v).mp my) ((r.image lh w).mp mz)
  intro j k f x y g u v ka leg xy h p q
  have kh := (Le_d.pred Z ctx.idx.left).mpr ka
  obtain ⟨l,s⟩ := ctx.stage.bounds (ctx.old_index kh) leg xy
  exact ctx.natural kh ((r.image kh leg).mp h) xy ((r.point (ctx.ins.down kh leg.1) l).mp p)
    ((r.point kh s).mp q)

theoremₛ first (r : RightGraph D E H i t V τ m) : First_d E i t m :=
  fun _ _ l h => (r.point ctx.ins.first l).mpr (ctx.carry_first h)

theoremₛ right (r : RightGraph D E H i t V τ m) : Right_d E a b i m := by
  refine ⟨ctx.idx.ia,⟨?_,?_,?_⟩,⟨(r.level ctx.ins.first).mpr ctx.idx.start,?_⟩,
    ⟨t,ctx.copy.leg ctx.ins.last ctx.ins.enter,ctx.first r⟩,?_⟩
  · exact fun _ ji => (r.level (ctx.ins.down ctx.ins.first ji)).mpr (ctx.idx.fixed _ ji)
  · exact fun _ ji _ lab => (r.point (ctx.ins.down ctx.ins.first ji) lab).mpr (.inl ⟨ji,rfl⟩)
  · exact fun _ ki _ _ p => (r.image (ctx.ins.down ctx.ins.first ki) p).mpr (ctx.fixed_image ki p)
  · intro y ay yb
    obtain ⟨j,p⟩ := ctx.idx.onto ay yb
    exact ⟨j,ctx.idx.ij p ay,ctx.idx.ja p,(r.level (ctx.idx.map.fn.bound_l p).1).mpr p⟩
  intro j k u v g ij jk ka p q h
  have kh := (Le_d.pred Z ctx.idx.left).mpr ka
  have jh := ctx.ins.down kh jk
  obtain ⟨f,l⟩ := (ctx.full ij jk ((r.level jh).mp p) ((r.level kh).mp q)).mp h
  have n := ctx.copy.leg kh l.1
  exact ⟨f,n,(r.image kh n).mpr (.inr ⟨ij,l⟩)⟩

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo

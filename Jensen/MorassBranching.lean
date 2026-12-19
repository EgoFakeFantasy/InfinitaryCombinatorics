import MorassCollision

/-! # Terminal extension without a straightening hypothesis

Find two paths extending a common visible prefix which still agree
above the source. At their first split the lower path bounds the
image point inside the old width. The upper path bounds the whole
map obtained by using the identity for its final step.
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

theoremₛ Line.room_of_branching (ctx : Line Z D κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ) :
    Room_d D κ P := by
  intro p mp i x ix
  have hp := ctx.path mp
  obtain ⟨l,q,r,y,mq,mr,ne,⟨il,_,a⟩,⟨_,_,b⟩,ly,ly'⟩ :=
    ctx.collision base ht width big mp (hp.idx ix)
  have hq := ctx.path mq
  have hr := ctx.path mr
  obtain ⟨j,k,t,v,w,lj,s,kt,kt',jv,jw,n⟩ := ctx.diverge hq hr ne ly ly'
  have jk := hq.idx jv
  have kj := s.predecessor_mem
  obtain ⟨u,B,c⟩ := ctx.cell (ctx.down jk kj)
  obtain ⟨z,jz⟩ := hp.get jk
  have e := hp.edge (ctx.earlier jk lj il) ix jz
  have d := a.later ctx.toStage hp hq lj jz
  have f := b.later ctx.toStage hp hr lj jz
  have lo {v} (l : z = v ∨ M.mem z v) (vu : M.mem v u) : M.mem z u :=
    l.elim (fun h => h.symm ▸ vu) ((ctx.row (ctx.down jk kj) c).1.transitive _ vu _)
  rcases ctx.straddle jk s c (hq.edge kj kt jv) (hr.edge kj kt' jw) n with ⟨vu,wu⟩|⟨wu,vu⟩
  · obtain ⟨g,m,xz,h⟩ := ctx.fit jk s c e (lo (d.le hq jv) vu) (hr.point jw) wu
    exact ⟨j,jk,r,mr,w,z,g,jw,f,m,xz,h⟩
  obtain ⟨g,m,xz,h⟩ := ctx.fit jk s c e (lo (f.le hr jw) wu) (hq.point jv) vu
  exact ⟨j,jk,q,mq,v,z,g,jv,d,m,xz,h⟩

theoremₛ Chain_d.append_top (chain : Chain_d D κ Q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) Q κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  obtain ⟨P,c⟩ := closure_ex Z D κ Q
  have ctx := c.line chain d base
  have size : ¬ M.CardinalLessOrEqual (pairs Z) P κ := fun h =>
    big (smaller Z (ZF.exists_inclusionInjection Z (pairs Z) (c.sub chain)) h)
  exact ctx.complete base ht width (ctx.room_of_branching base ht width size) size

end InfinitaryCombinatorics.Jensen.Morass

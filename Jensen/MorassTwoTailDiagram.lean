import MorassTwoTailDirected

/-! # The lower diagram through the new endpoint

Verify the forks, coverage and full row axioms on the internal
table. Every point of a new row is already hit from row a.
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


namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ fork (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (cy : Cell_d E y w B) (cx : Cell_d E x v A) (s : M.SuccessorOf y x) :
    Fork_d x v B := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have kh := (ctx.idx.map.fn.bound_l q).1
  have xy := s.predecessor_mem
  have ax := (Le_d.pred Z s).mp ((ctx.idx.map.strict ctx.idx.start q).mp ik)
  obtain ⟨j,ij,jk,p⟩ := ctx.idx.invert q xy (ax.not_lt Z ((ctx.idx.big.mem yk).mem xy))
  have jh := ctx.ins.down kh jk
  obtain ⟨u,C,cj⟩ := ctx.ins.cell jh
  obtain ⟨_,_,ck⟩ := ctx.ins.cell kh
  obtain ⟨R,r⟩ := ctx.decode ij p cx
  obtain ⟨S,l⟩ := ctx.decode (.inr ik) q cy
  have old := ctx.idx.pred p q s
  have cp : CopyFork Z D H i a t V j k u C R S v w :=
    ⟨ctx.ins,ij,kh,old,cj,r,l⟩
  obtain ⟨f,g,m,fix,n,⟨d,du,dg,z,dz,o⟩,cases⟩ := (ctx.ins.row kh ck).fork old cj
  have mf : Map_d D j k f := ⟨jk,_,_,ck,m⟩
  have mg : Map_d D j k g := ⟨jk,_,_,ck,n⟩
  obtain ⟨f',e⟩ := ctx.place kh mf
  obtain ⟨g',h⟩ := ctx.place kh mg
  have read : ∀ h, Rd_entry_d x h B ↔ TailLeg_d D i t V j k h :=
    fun _ => (ctx.lookup yk cy xy).trans (ctx.full ij jk p q)
  obtain ⟨d',b'⟩ := ctx.ins.bar ij jh r (show Pt_d D j d from ⟨u,C,cj,du⟩)
  have jump := cp.split mg (h.read Z r l) dg dz o b'
  refine ⟨f',g',(read _).mpr ⟨f,e⟩,cp.fixed mf (e.read Z r l) fix,
    (read _).mpr ⟨g,h⟩,⟨d',b'.mem r,jump⟩,?_⟩
  intro a' u'
  obtain ⟨_,a''⟩ := (read _).mp u'
  rcases cases _ (ctx.ins.entry kh ck a''.1) with rfl|rfl
  · exact .inl (a''.unique Z e)
  exact .inr (a''.unique Z h)

theoremₛ cover (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (cy : Cell_d E y w B) (zw : M.mem z w) :
    ∃ f x, Rd_entry_d a f B ∧ Rd_entry_d x z f := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have kh := (ctx.idx.map.fn.bound_l q).1
  obtain ⟨S,l⟩ := ctx.decode (.inr ik) q cy
  obtain ⟨d,u,b'⟩ := l.from_rank zw
  obtain ⟨c,e,p,m,h⟩ := ctx.ins.pull kh (.inl rfl) ik (l.read b')
  obtain ⟨_,r⟩ := ctx.start
  obtain ⟨x,slot⟩ := r.get p
  obtain ⟨f,n⟩ := ctx.place kh m
  have ay := (ctx.idx.map.strict ctx.idx.start q).mp ik
  exact ⟨f,x,(ctx.lookup yk cy ay).mpr ((ctx.full (.inl rfl) ik ctx.idx.start q).mpr ⟨e,n⟩),
    ((n.read Z r l).2 x z).mpr ⟨c,d,u,slot,h,b'⟩⟩

theoremₛ row (ik : M.mem i k) (q : Rd_entry_d k y τ) (cy : Cell_d E y w B) :
    Row_d E y w B := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have kh := (ctx.idx.map.fn.bound_l q).1
  have ay := (ctx.idx.map.strict ctx.idx.start q).mp ik
  obtain ⟨_,l⟩ := ctx.decode (.inr ik) q cy
  refine ⟨l.1,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,ck⟩ := ctx.ins.cell kh
    obtain ⟨x,xu⟩ := (ctx.ins.row kh ck).2.1
    obtain ⟨z,m⟩ := ctx.ins.bar (.inr ik) kh l (show Pt_d D k x from ⟨_,_,ck,xu⟩)
    exact ⟨z,m.mem l⟩
  · intro empty
    exact (empty _ ay).elim
  · exact fun _ xy _ _ cx _ h => ctx.arrow yk cx cy ((ctx.lookup yk cy xy).mp h)
  · exact fun _ zy _ _ cz _ xz => ctx.triangle ik q cy cz xz zy
  · exact fun _ _ _ _ cx s => ctx.fork ik q cy cx s
  · exact fun lim _ xy _ _ f' g' => ctx.join_row ik q lim cy xy f' g'
  exact fun _ _ _ zw => ⟨a,ay,ctx.cover ik q cy zw⟩

theoremₛ stage : Stage Z E K := by
  refine ⟨ctx.idx.big,ctx.table,?_⟩
  intro y yk w B c
  rcases ctx.idx.cases yk with yh|⟨_,ik,q⟩
  · exact (ctx.ins.row yh ((ctx.copy _ yh _ _).mp c)).change
      fun _ xy => ctx.copy _ (ctx.ins.down yh xy)
  exact ctx.row ik q c

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo

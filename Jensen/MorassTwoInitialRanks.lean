import MorassTwoReferenceRank
import MorassTwoDirectWidth
import MorassTwoProjectLimit

/-! # The entire initial interval of path ranks

Any narrow ordinary diagram of regular uncountable height θ has
its first θ ranks. Add the direct row, take an ancestor path there
and transport it back. The path at β < θ is constant with value β
at every index greater than β.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

theoremₛ Copies_d.same_rects (c : Copies_d θ D F) : SameRects_d D F θ := by
  intro j jt i a b x y
  exact ⟨fun ⟨f,m,u,v⟩ => ⟨f,c.leg jt m,u,v⟩,fun ⟨f,m,u,v⟩ => ⟨f,c.back.leg jt m,u,v⟩⟩

theoremₛ SameRects_d.position (c : SameRects_d D F θ) (base : Base Z ω θ)
    (src : Stage Z D θ) (dst : Stage Z F θ) (h : Position_d D θ p β) :
    Position_d F θ p β := by
  obtain ⟨_,_,_,b,r⟩ := h
  exact ⟨_,_,_,b.transfer base src dst (fun _ => ⟨c.paths dst base.lim,
    c.symm.paths src base.lim⟩),r⟩

theoremₛ initial_path (base : Base Z ω θ) (d : Diagram_d D θ) (n : NarrowLevels_d D θ θ)
    (m : M.mem β θ) :
    ∃ p, Position_d D θ p β ∧ ∀ i, M.mem i θ → M.mem β i → Rd_entry_d i β p := by
  have st : Stage Z D θ := ⟨base.ord,d⟩
  obtain ⟨J,_,j⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨F,r,t⟩ := direct_row st base.lim j
  have tj := j.predecessor_mem
  obtain ⟨A,c⟩ := r.width t tj base.lim n
  obtain ⟨p,k⟩ := Ancestors_d.make t tj (show Pt_d F θ β from ⟨_,_,c,m⟩)
  have cp := (r.copy Z base.ord).same
  have pos := k.position base t tj c m
  refine ⟨p,cp.back.same_rects.position base (proper_stage t tj) st pos,?_⟩
  intro i it bi
  have ij := t.down tj it
  obtain ⟨w,B,b⟩ := t.cell ij
  have bw := (index_le_width t ij b).below (t.row ij b).1 bi
  obtain ⟨f,l,fix⟩ := t.fixed_map (Initial.inclusions t) tj it b
  exact k.hit t tj ⟨f,l,fix _ bw⟩

theoremₛ Position_d.only (left : Position_d D θ p β) (right : Position_d D θ q β)
    (Z : M.Models ZF) : p = q := by
  obtain ⟨_,_,_,b,r⟩ := left
  obtain ⟨_,_,_,a,s⟩ := right
  obtain rfl := ((b.listing Z).unique Z (a.listing Z)).1
  exact b.2.2.2.2.1 _ _ _ r s

theoremₛ Position_d.stable (h : Position_d D θ p β) (base : Base Z ω θ)
    (d : Diagram_d D θ) (n : NarrowLevels_d D θ θ) (m : M.mem β θ)
    (it : M.mem i θ) (bi : M.mem β i) : Rd_entry_d i β p := by
  obtain ⟨_,k,v⟩ := initial_path base d n m
  exact k.only h Z ▸ v _ it bi

theoremₛ initial_iff (base : Base Z ω θ) (d : Diagram_d D θ) (n : NarrowLevels_d D θ θ)
    (hp : Path_d D θ p) (m : M.mem β θ) :
    Position_d D θ p β ↔ ∀ i, M.mem i θ → ∃ j, M.mem i j ∧ Rd_entry_d j β p := by
  obtain ⟨q,k,v⟩ := initial_path base d n m
  constructor
  · intro h i it
    obtain ⟨j,jt,ij,bj⟩ := higher Z base.lim it m
    exact ⟨j,ij,h.stable base d n m jt bj⟩
  intro cof
  have eq : p = q := by
    apply hp.final (Z := Z) ⟨base.ord,d⟩ k.path
    intro i it
    obtain ⟨l,lt,il,bl⟩ := higher Z base.lim it m
    obtain ⟨j,lj,s⟩ := cof _ lt
    have t := (base.ord.mem (hp.idx s)).transitive _ lj
    exact ⟨j,t _ il,β,s,v _ (hp.idx s) (t _ bl)⟩
  exact eq.symm ▸ k

end InfinitaryCombinatorics.Jensen.MorassTwo

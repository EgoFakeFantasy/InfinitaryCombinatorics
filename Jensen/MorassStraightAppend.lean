import MorassStraightInclusions
import MorassSuccessorRow

/-! # Preservation of straightening at a limit row

Any map into the appended row is read from a view. Its target rank
recovers the source point of the corresponding path, which can now
be realized by a straight gate.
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

theoremₛ Numbered.straight_append (ctx : Numbered Z D h P T w)
    (room : StraightRoom D h P) (st : Straighten_d D h) (s : M.SuccessorOf l h)
    (a : Append_d D h E w A) (read : ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f) :
    Straighten_d E l := by
  intro j jl i x y e
  rcases pred_cases Z s jl with rfl|jh
  · obtain ⟨g,⟨ij,v,B,c,m⟩,xy⟩ := e
    obtain ⟨rfl,rfl⟩ := (a.2 _ _).mp c
    obtain ⟨k,q,r,d⟩ := (read _ _).mp m
    obtain ⟨_,p,_,_,py⟩ := d.read xy
    obtain ⟨f,b,xv,t⟩ := ctx.straight_gate room (d.hit ctx xy py) py
    exact ⟨f,⟨ij,_,_,c,(read i f).mpr b⟩,xv,t⟩
  exact a.straight st _ jh _ _ _ e

theoremₛ Extension.preserve (ext : Extension Z D h P T w)
    (room : StraightRoom D h P) (st : Straighten_d D h) (s : M.SuccessorOf l h)
    (width : NarrowLevels_d D h κ) (wk : M.mem w κ) :
    ∃ E A, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Straighten_d E l ∧ Inclusions_d E l ∧ Enumeration_d D P T w ∧
      Carries_d D P T A ∧ ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f := by
  obtain ⟨E,A,a,stage,narrow,en,carries,read⟩ := ext.append width wk s
  have t := ext.straight_append room st s a read
  exact ⟨E,A,a,stage,narrow,t,stage.straight_includes t,en,carries,read⟩

theoremₛ Chain_d.open_recurrent (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (size : Few_d (pairs Z) κ Q)
    (jump : RecurrentJumps_d D h Q)
    (more : ∀ p, M.mem p Q → ∃ q, M.mem q Q ∧ Below_d D p q) :
    ∃ P T w, Closure_d D h Q P ∧ M.MemberSubset Q P ∧ Extension Z D h P T w ∧
      M.mem w κ ∧ StraightRoom D h P := by
  obtain ⟨P,c⟩ := closure_ex Z D h Q
  have line := c.recurrent_line ctx chain ord jump.marks
  obtain ⟨T,w,b⟩ := line.enumerate
  have wk := b.small_width base hk width size (c.sub chain) fun p mp => ((c p).mp mp).2
  have jumps : CofinalJumps_d D h Q := by
    intro p mp
    obtain ⟨q,mq,pq⟩ := more p mp
    exact ⟨q,mq,pq,jump.jumps mq⟩
  exact ⟨P,T,w,c,c.sub chain,⟨b,c.jump_room ctx chain jumps⟩,wk,
    c.recurrent_room ctx chain ord jump (ctx.straight_includes st) st more⟩

theoremₛ Chain_d.open_extension (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (size : Few_d (pairs Z) κ Q)
    (jump : StableJumps_d D h Q)
    (more : ∀ p, M.mem p Q → ∃ q, M.mem q Q ∧ Below_d D p q) :
    ∃ P T w, Closure_d D h Q P ∧ M.MemberSubset Q P ∧ Extension Z D h P T w ∧
      M.mem w κ ∧ StraightRoom D h P :=
  chain.open_recurrent ctx base hk width st ord size (jump.recurrent ctx chain) more

end InfinitaryCombinatorics.Jensen.Morass

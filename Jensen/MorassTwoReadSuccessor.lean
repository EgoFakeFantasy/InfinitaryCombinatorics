import MorassTwoEntranceGap

/-! # Continuity across a successor with moving labels

Only an active entrance strictly between the source and the target,
including the target itself, needs inspection. An entrance to the left
of the source may move arbitrarily many labels.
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


theoremₛ Right_d.congr (r : Right_d D a b c m) (oa : M.IsOrdinal a)
    (p : Equal_d D a m n) (q : Equal_d D a n m) : Right_d D a b c n := by
  refine ⟨r.1,p.fixed oa r.1 r.2.1,⟨p.1 _ _ (.inr r.1) r.2.2.1.1,?_⟩,?_,?_⟩
  · intro y ay yb
    obtain ⟨x,l,h,xy⟩ := r.2.2.1.2 _ ay yb
    exact ⟨x,l,h,p.1 _ _ h xy⟩
  · obtain ⟨d,l,h⟩ := r.2.2.2.1
    exact ⟨d,l,fun _ _ t e => p.2.1 _ _ _ (.inr r.1) t (h _ _ t e)⟩
  intro i j u v t ci ij ja iu jv l
  obtain ⟨e,k,im⟩ := r.2.2.2.2 _ _ _ _ _ ci ij ja (q.1 _ _ (.inr (ja.below oa ij)) iu)
    (q.1 _ _ ja jv) l
  exact ⟨e,k,p.2.2 _ _ _ _ ja k im⟩

theoremₛ Transition_d.branch (row : Transition_d D U k b)
    (oa : M.IsOrdinal a) (s : M.SuccessorOf k j) (cj : Cell_d U j a A)
    (l : Leg_d U j k m) :
    FixedBelow_d D a m ∨ ∃ c, Right_d D a b c m := by
  obtain ⟨_,_,c,r,h,t⟩ := row.step s cj
  rcases t _ l with eq|⟨_,f⟩
  · exact .inr ⟨_,h.congr oa (eq.symm (row.map cj l) (row.map cj r) oa) eq⟩
  exact .inl f.2.1

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ read_crossing (q : SquareLeg_d D a m i j u v f g)
    (r : Right_d D a b c m) (ic : M.mem i c) (cj : Le_d c j)
    (h : ReadsCut_d f x y) (block : PointInterval_d m j y t)
    (no : ¬ EntranceGap_d D a m c j y) : ∃ s, ReadsCut_d g s t := by
  have e := ctx.em.level_eq (.inr (ctx.old q)) q.2.2.1 (r.2.1.1 _ ic)
  subst u
  obtain ⟨⟨z,yz,u⟩,v'⟩ := block
  refine ⟨x,ctx.fixed_source q h ⟨⟨z,yz,u⟩,v'⟩ ?_ yz (r.2.1.2.1 _ ic)⟩
  rcases cj with rfl|lt
  · obtain rfl := ctx.em.level_eq q.1 q.2.2.2.1 r.2.2.1.1
    exact ctx.at_entrance q r h yz no
  exact ctx.through_entrance q r ic lt h yz no

theoremₛ read_successor (q : SquareLeg_d D a m i j u v f g)
    (ja : M.mem j a) (branch : FixedBelow_d D a m ∨ ∃ c, Right_d D a b c m)
    (h : ReadsCut_d f x y) (block : PointInterval_d m j y t)
    (no : ∀ c, Right_d D a b c m → M.mem i c → Le_d c j → ¬ EntranceGap_d D a m c j y) :
    ∃ s, ReadsCut_d g s t := by
  have oa := ctx.low.ord.mem ctx.src
  rcases branch with fix|⟨c,r⟩
  · exact ctx.read_across q (fun _ => ctx.below_fixed q fix oa ja) h block
  rcases oa.compare_eq_l Z.1 (ctx.old q) r.1 with eq|ic|ci
  · exact ctx.read_across q (fun _ => ctx.reflect_tail q r.2.2.1 (.inl eq.symm)) h block
  · rcases oa.compare_eq_l Z.1 r.1 ja with eq|cj|jc
    · exact ctx.read_crossing q r ic (.inl eq) h block (no _ r ic (.inl eq))
    · exact ctx.read_crossing q r ic (.inr cj) h block (no _ r ic (.inr cj))
    exact ctx.read_across q (fun _ => ctx.below_fixed q r.2.1 (oa.mem r.1) jc) h block
  exact ctx.read_across q (fun _ => ctx.reflect_tail q r.2.2.1 (.inr ci)) h block

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo

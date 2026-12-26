import MorassTwoCommonSuffix

/-! # Transport of common suffixes under vertical composition

If the second map skips a level at the intermediate endpoint,
pull its suffix back. If the first map skips a level, transport
its suffix by the second map. A further suffix in the second
map can then be prefixed to the transported one.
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


namespace Through
variable (v₀ : Through D a b c h f g)
include v₀

theoremₛ pull_suffix (xa : Le_d x a) (xz : Level_d f x z)
    (s : Suffix_d D g z r y d) : Suffix_d D h x r y d := by
  have zb := v₀.first.le xa xz
  refine ⟨s.1,?_,?_⟩
  · intro p q lab t
    obtain ⟨_,l,_,w⟩ := v₀.eq.point v₀.first v₀.last v₀.full xa zb xz lab t
    exact s.2.1 _ _ l w
  intro u v e t l w k
  obtain ⟨_,n,m,b'⟩ := v₀.eq.level v₀.first v₀.last v₀.full (.inr (xa.below v₀.ord l.1)) w
  obtain ⟨_,leg,_,image⟩ := v₀.eq.image v₀.first v₀.last v₀.full xa n zb m xz l k v₀.ord
  exact s.2.2 _ _ _ _ leg b' image

theoremₛ carry_point (st : Stage Z D N) (bn : M.mem b N)
    (xa : Le_d x a) (xz : Level_d f x z) (lw : Level_d g l w)
    (s : Suffix_d D f x l z d) (im : Image_d g l z d m)
    (lab : Label_d D x p) (pq : Point_d h x p q) :
    ∃ t u, Label_d D l t ∧ Point_d g l t u ∧ Rd_entry_d u q m := by
  have zb := v₀.first.le xa xz
  have zn := zb.inside st.ord bn
  obtain ⟨_,i,j,k⟩ := v₀.eq.point v₀.first v₀.last v₀.full xa zb xz lab pq
  obtain ⟨t,b'⟩ := s.2.1 _ _ lab j
  have lt' := (st.bounds zn s.1 b').1
  obtain ⟨u,_,a',_⟩ := v₀.last.fn.point (.inr (zb.below (st.ord.mem bn) s.1.1)) lw lt'
  exact ⟨t,u,lt',a',v₀.last.2.2.2 _ _ _ _ _ _ _ _ zb s.1 b' im a' k⟩

theoremₛ carry_arrow (xa : Le_d x a) (xz : Level_d f x z)
    (ob : M.IsOrdinal b) (lw : Level_d g l w)
    (s : Suffix_d D f x l z d) (im : Image_d g l z d m)
    (leg : Leg_d D u x e) (uv : Level_d h u v) (img : Image_d h u x e t) :
    ∃ i p q, Leg_d D i l p ∧ Level_d g i v ∧ Leg_d D v w q ∧
      Image_d g i l p q ∧ Product_d q m t := by
  have zb := v₀.first.le xa xz
  have lb : Le_d l b := .inr (zb.below ob s.1.1)
  obtain ⟨i,ib,ui,iv⟩ := v₀.eq.level v₀.first v₀.last v₀.full
    (.inr (xa.below v₀.ord leg.1)) uv
  obtain ⟨r',k,z',j⟩ := v₀.eq.image v₀.first v₀.last v₀.full xa ib zb ui xz leg img v₀.ord
  obtain ⟨p,b',a'⟩ := s.2.2 _ _ _ _ leg ui z'
  obtain ⟨q,r,h',_⟩ := v₀.last.fn.image lb iv lw b'
  exact ⟨i,p,q,b',iv,r,h',v₀.last.2.2.1 _ _ _ _ _ _ _ _ _ zb b' s.1 k a' h' im j⟩

theoremₛ carry_suffix (st : Stage Z D N) (bn : M.mem b N)
    (xa : Le_d x a) (xz : Level_d f x z) (zy : Level_d g z y)
    (lr : Level_d g l r) (s : Suffix_d D f x l z d) :
    ∃ m, Suffix_d D h x r y m := by
  obtain ⟨m,n,im,_⟩ := v₀.last.fn.image (v₀.first.le xa xz) lr zy s.1
  refine ⟨m,n,?_,?_⟩
  · intro p q lab pq
    obtain ⟨_,_,_,_,t⟩ := v₀.carry_point st bn xa xz lr s im lab pq
    exact ⟨_,t⟩
  intro u v e t b' uv j
  obtain ⟨_,_,_,_,_,k,_,w⟩ := v₀.carry_arrow xa xz (st.ord.mem bn) lr s im b' uv j
  exact ⟨_,k,w⟩

theoremₛ join_suffix (st : Stage Z D N) (bn : M.mem b N) (yn : M.mem y N)
    (xa : Le_d x a) (xz : Level_d f x z) (zy : Level_d g z y)
    (lw : Level_d g l w) (s : Suffix_d D f x l z d) (q : Suffix_d D g l r w n) :
    ∃ m, Suffix_d D h x r y m := by
  obtain ⟨m,p,im,_⟩ := v₀.last.fn.image (v₀.first.le xa xz) lw zy s.1
  obtain ⟨t,b',mul⟩ := st.compose yn q.1 p
  refine ⟨t,b',?_,?_⟩
  · intro i j lab h'
    obtain ⟨_,_,a',v,k⟩ := v₀.carry_point st bn xa xz lw s im lab h'
    obtain ⟨_,rd⟩ := q.2.1 _ _ a' v
    exact ⟨_,mul _ _ _ rd k⟩
  intro u v e k leg uv j
  obtain ⟨_,_,_,z',w',_,i,pr⟩ := v₀.carry_arrow xa xz (st.ord.mem bn) lw s im leg uv j
  obtain ⟨_,a',y'⟩ := q.2.2 _ _ _ _ z' w' i
  refine ⟨_,a',?_⟩
  intro u' v' w' l' r'
  obtain ⟨_,p',q'⟩ := st.mid yn q.1 p b' mul r'
  exact pr _ _ _ (y' _ _ _ l' p') q'

end Through

end InfinitaryCombinatorics.Jensen.MorassTwo

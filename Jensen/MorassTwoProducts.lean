import MorassTwoStages

/-! # Products of coded embeddings

Reading a composed graph recovers its intermediate value. The three
readings give the change of parentheses used in mixed-source reduction.
No well-foundedness of the model's membership relation is assumed.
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

namespace Vertical_d

theoremₛ level (v : Vertical_d D a f g p) (s : Embedding_d D a b f)
    (t : Embedding_d D b c g) (r : Embedding_d D a c p)
    (l : Le_d i a) (h : Level_d p i x) :
    ∃ j, Le_d j b ∧ Level_d f i j ∧ Level_d g j x := by
  obtain ⟨j,m,e,_⟩ := s.fn.level l
  obtain ⟨y,_,u,_⟩ := t.fn.level m
  exact ⟨j,m,e,(r.level_eq l (v.1 _ _ _ l e u) h) ▸ u⟩

theoremₛ point (v : Vertical_d D a f g p) (s : Embedding_d D a b f)
    (t : Embedding_d D b c g) (r : Embedding_d D a c p)
    (l : Le_d i a) (m : Le_d j b) (ij : Level_d f i j)
    (e : Label_d D i x) (h : Point_d p i x z) :
    ∃ y, Label_d D j y ∧ Point_d f i x y ∧ Point_d g j y z := by
  obtain ⟨k,_,jk,_⟩ := t.fn.level m
  obtain ⟨y,u,xy,_⟩ := s.fn.point l ij e
  obtain ⟨w,_,yw,_⟩ := t.fn.point m jk u
  exact ⟨y,u,xy,(r.point_eq l e (v.2.1 _ _ _ _ _ l e ij xy yw) h) ▸ yw⟩

theoremₛ image (v : Vertical_d D a f g p) (s : Embedding_d D a b f)
    (t : Embedding_d D b c g) (r : Embedding_d D a c p)
    (l : Le_d j a) (m : Le_d u b) (n : Le_d w b) (iu : Level_d f i u) (jw : Level_d f j w)
    (e : Leg_d D i j x) (h : Image_d p i j x z) (o : M.IsOrdinal a) :
    ∃ y, Leg_d D u w y ∧ Image_d f i j x y ∧ Image_d g u w y z := by
  obtain ⟨k,_,uk,_⟩ := t.fn.level m
  obtain ⟨d,_,wd,_⟩ := t.fn.level n
  obtain ⟨y,u',xy,_⟩ := s.fn.image l iu jw e
  obtain ⟨t',_,yt,_⟩ := t.fn.image n uk wd u'
  have ik := v.1 _ _ _ (.inr (l.below o e.1)) iu uk
  have jd := v.1 _ _ _ l jw wd
  exact ⟨y,u',xy,(r.image_eq l e ik jd (v.2.2 _ _ _ _ _ _ _ l e iu jw xy yt) h) ▸ yt⟩

/-- If `p = g ∘ f`, `q = h ∘ g` and `r = q ∘ f`, then `r = h ∘ p`.
All members of the three diagrams are the original codes. -/
theoremₛ assoc (v : Vertical_d D a f g p) (w : Vertical_d D b g h q)
    (u : Vertical_d D a f q r) (s : Embedding_d D a b f)
    (t : Embedding_d D b c g) (m : Embedding_d D a c p) (o : M.IsOrdinal a) :
    Vertical_d D a p h r := by
  refine ⟨?_,?_,?_⟩
  · intro i k l ia ik kl
    obtain ⟨j,jb,ij,jk⟩ := v.level s t m ia ik
    exact u.1 _ _ _ ia ij (w.1 _ _ _ jb jk kl)
  · intro i k x z d ia e ik xz zd
    obtain ⟨j,jb,ij,jk⟩ := v.level s t m ia ik
    obtain ⟨y,p,xy,yz⟩ := v.point s t m ia jb ij e xz
    exact u.2.1 _ _ _ _ _ ia e ij xy (w.2.1 _ _ _ _ _ jb p jk yz zd)
  intro i j x y e l d ja z ix jy el ld
  obtain ⟨k,kb,ik,kx⟩ := v.level s t m (.inr (ja.below o z.1)) ix
  obtain ⟨n,nb,jn,ny⟩ := v.level s t m ja jy
  obtain ⟨a,p,ea,al⟩ := v.image s t m ja kb nb ik jn z el o
  exact u.2.2 _ _ _ _ _ _ _ ja z ik jn ea (w.2.2 _ _ _ _ _ _ _ nb p kx ny al ld)

end Vertical_d

end InfinitaryCombinatorics.Jensen.MorassTwo

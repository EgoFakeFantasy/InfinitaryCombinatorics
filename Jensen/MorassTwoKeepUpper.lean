import MorassTwoLowerCopy

/-! # Keeping the old upper system during an extension below

Use one common lower copy for all the old rows. The limit proof
retains the original witnesses for levels, points and whole arrows,
and the same common last factors.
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


namespace LowerCopy
variable (cp : LowerCopy Z D E N)
include cp

theoremₛ triple (an' : M.mem a N) (t : Triple_d D U i j k a) : Triple_d E U i j k a := by
  constructor
  · intro p q l r
    obtain ⟨h,e,v⟩ := t.1 _ _ l r
    exact ⟨h,e,cp.vertical an' v⟩
  intro h e
  obtain ⟨p,q,l,r,v⟩ := t.2 _ e
  exact ⟨p,q,l,r,cp.vertical an' v⟩

theoremₛ amalgamation (an' : M.mem a N) (bn : M.mem b N)
    (row : Transition_d D U k b) (c : Cell_d U j a A)
    (p : Amalgamation_d D U j k a b) : Amalgamation_d E U j k a b := by
  obtain ⟨lefts,m,d,leg,rt,all⟩ := p
  refine ⟨?_,m,d,leg,cp.right an' bn (row.map c leg) rt,?_⟩
  · intro f e
    obtain ⟨l,h,v⟩ := lefts _ (cp.back.leg bn e)
    exact ⟨l,h,cp.left an' bn v⟩
  intro f e
  rcases all _ e with r|⟨t',l⟩
  · exact .inl (cp.equal an' r)
  exact .inr ⟨t',cp.left an' bn l⟩

theoremₛ limit (bn : M.mem b N) (lim : Limit_d D U k b)
    (below : ∀ {j a A}, M.mem j k → Cell_d U j a A → M.mem a N) : Limit_d E U k b := by
  obtain ⟨join,levels,points,arrows⟩ := lim
  refine ⟨?_,levels,?_,?_⟩
  · intro i ik a A f g c u v
    obtain ⟨j,jk,ij,t,p,q,l,r,s,x,y⟩ := join _ ik _ _ _ _ c u v
    exact ⟨j,jk,ij,t,p,q,l,r,s,cp.vertical (below ik c) x,cp.vertical (below ik c) y⟩
  · intro y v yb lab
    obtain ⟨i,ik,a,A,f,x,u,c,l,xa,p,r,s⟩ := points y v yb
      (cp.back.label (yb.inside cp.ord bn) lab)
    exact ⟨i,ik,a,A,f,x,u,c,l,xa,cp.label (xa.inside cp.ord (below ik c)) p,r,s⟩
  intro u v t' vb leg
  obtain ⟨i,ik,a,A,f,x,y,e,c,l,ya,p,r,s,d⟩ := arrows u v t' vb
    (cp.back.leg (vb.inside cp.ord bn) leg)
  exact ⟨i,ik,a,A,f,x,y,e,c,l,ya,cp.leg (ya.inside cp.ord (below ik c)) p,r,s,d⟩

theoremₛ stages (oh : M.IsOrdinal H) (n : NarrowLevels_d U H N)
    (s : Stages_d D U H) : Stages_d E U H := by
  refine ⟨s.1,?_⟩
  intro k kh b B c
  have bn := n k kh b B c
  obtain ⟨o,ne,row⟩ := s.2 _ kh _ _ c
  have below : ∀ {j a A}, M.mem j k → Cell_d U j a A → M.mem a N :=
    fun {_ _ _} jk l => n _ (oh.transitive _ kh _ jk) _ _ l
  refine ⟨o,ne,?_,?_,?_,?_⟩
  · exact fun _ jk _ _ _ l e => cp.embedding (below jk l) bn (row.map l e)
  · intro j jk i ij a A l
    exact cp.triple (below ((oh.mem kh).transitive _ jk _ ij) l) (row.triple ij jk l)
  · exact fun _ jk _ _ l t => cp.amalgamation (below jk l) bn row l (row.step t l)
  exact fun h => cp.limit bn (row.limit h) below

end LowerCopy

end InfinitaryCombinatorics.Jensen.MorassTwo

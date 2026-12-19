import MorassLimitSlices

/-! # The lower carriers of a limiting crossing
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

theoremₛ Horizon_d.at_limit (hw : M.IsOmega ω) (il : M.IsLimitOrdinal i)
    (req : Approximates Z ω i X fun _ Y => Horizon_d (pairs Z) ω h β Y) :
    Horizon_d (pairs Z) ω h β X := by
  constructor
  · intro z zb zx
    obtain ⟨_,sub,_,_,zy,g⟩ := (req.mark hw zx).one hw il
    obtain ⟨α,ab,ay,u⟩ := g.1 _ zb zy
    exact ⟨α,ab,sub _ ay,u⟩
  intro α ab ax ha
  have atα := req.mark hw ax
  constructor
  · intro b ba bx r
    obtain ⟨_,sub,_,_,by',ay,g⟩ := (atα.mark hw bx).one hw il
    obtain ⟨η,m,n,u⟩ := (g.2 _ ab ay ha).1 _ ba by' r
    exact ⟨η,m,sub _ n,u⟩
  intro no
  obtain ⟨_,sub,_,_,ay,g⟩ := atα.one hw il
  obtain ⟨b,ba,by',v⟩ := (g.2 _ ab ay ha).2 no
  exact ⟨b,ba,sub _ by',v⟩

theoremₛ LowerPoint_d.at_limit (arc : Archive Z ω T A)
    (il : M.IsLimitOrdinal i) (ih : M.MemberSubset i h)
    (req : Approximates Z ω i X fun j Y => LowerPoint_d (pairs Z) ω A h α Y j) :
    LowerPoint_d (pairs Z) ω A h α X i := by
  obtain ⟨_,sub,_,_,V,N,D,R,F,t,p,_,l,u,m,_⟩ := req.one arc.hw il
  obtain ⟨Q,c⟩ := slice_ex Z X V
  apply (lower_point_iff arc.hierarchy l u c).mpr
  refine ⟨sub _ m,SpanComparison_d.at_limit ((arc.good l.1).toBasis.cut l.2.2.2.1.1)
    il (sub_comp ih u.1.2.2.1.1) u.1.2.2.1.2.1 ?_⟩
  intro a ai q fq qr
  obtain ⟨Y,qy,yx,j,ji,aj,v⟩ := req a ai q fq (sub_comp qr c.left)
  obtain ⟨P,s⟩ := slice_ex Z Y V
  exact ⟨P,fun _ n => (s _).mpr ⟨qy _ n,c.right _ (qr _ n)⟩,
    s.mono c yx,j,ji,aj,((lower_point_iff arc.hierarchy l u s).mp v).2⟩

theoremₛ Branches_d.at_limit (arc : Archive Z ω T A)
    (il : M.IsLimitOrdinal i) (ih : M.MemberSubset i h)
    (req : Approximates Z ω i X fun j Y => Branches_d (pairs Z) ω A h β Y j) :
    Branches_d (pairs Z) ω A h β X i := by
  refine ⟨Horizon_d.at_limit arc.hw il (req.imply fun _ _ v => v.1),?_,?_⟩
  · intro η m n k V N D R F l b
    exact LowerTests_d.at_limit (arc.good b).toBasis il
      ((req.mark arc.hw n).imply fun _ _ ⟨a,v⟩ => v.2.1 _ m a k _ _ _ _ _ l b)
  intro α ab ax sm
  exact LowerPoint_d.at_limit arc il ih
    ((req.mark arc.hw ax).imply fun _ _ ⟨a,v⟩ => v.2.2 _ ab a sm)

end InfinitaryCombinatorics.Jensen.Morass

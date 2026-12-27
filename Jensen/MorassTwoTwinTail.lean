import MorassTwoTwinFirst

/-! # Both marked comparisons on one upper embedding

Record the two source coordinates, the two targets, the product leg and its
actual point maps. The later point map can have inherited jumps.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate TwinChange_d / morassTwoTwinChange_m (D U i k x y z w f g p q s t) in M :=
  ⟪∃ j r m n e d u v l, y ∈ r ∧ SingleWitness_d(D,U,i,j,x,y,m,d) ∧
    PointGraph_d(D,z,r,m,u) ∧ SingleWitness_d(D,U,j,k,r,w,n,l) ∧
    TwinLeg_d(D,U,i,k,x,y,z,w,m,n,e,d) ∧ PointGraph_d(D,z,w,e,v) ∧ Product_d(u,l,v) ∧
    RangeBound_d(D,y,d) ∧ RangeBound_d(D,w,v) ∧
    MarkChange_d(s,f,g,d) ∧ TransportedChange_d(t,p,q,u,v)⟫

theoremₛ TwinStart_d.finish (first : TwinStart_d D U i j x y z r f g p h s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (xz : M.mem x z)
    (mark : RowMark_d D z σ p) (mid : RowMark_d D r σ h)
    (last : Change_d D U j r h k w q t) : TwinChange_d D U i k x y z w f g p q s t := by
  obtain ⟨yr,site,_,_,_,_,one,bd,ch,u,mul⟩ := first
  obtain ⟨_,act,b,v⟩ := last
  obtain ⟨_,two⟩ := act.witness ctx kh
  obtain ⟨_,joint⟩ := one.join two ctx kh xz site u.1
  obtain ⟨_,pg,eq,b',new⟩ := joint.second ctx kh two u mark mid mul v b
  exact ⟨j,r,_,_,_,_,_,_,_,yr,one,u,two,joint,pg,eq,bd,b',ch,new⟩

theoremₛ TwinChange_d.first (p₀ : TwinChange_d D U i k x y z w f g p q s t) :
    ∃ j, M.mem i j ∧ M.mem j k ∧ Change_d D U i x f j y g s := by
  obtain ⟨j,_,_,_,_,d,_,_,_,_,m,_,n,_,_,_,b,_,h,_⟩ := p₀
  exact ⟨j,m.1.1,n.1.1,d,m.action,b,h⟩

theoremₛ TwinChange_d.level (p₀ : TwinChange_d D U i k x y z w f g p q s t) :
    ∃ a A c C e h, Cell_d U i a A ∧ Cell_d U k c C ∧ Leg_d U i k e ∧
      LevelMap_d a c e h ∧ TwinGap_d h x y z w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨l,_,_,_,_,_,_,ci,ck,r,b,_⟩,_⟩ := p₀
  exact ⟨_,_,_,_,_,_,ci,ck,l,r,b⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

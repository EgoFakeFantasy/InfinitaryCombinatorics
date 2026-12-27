import MorassTwoTwinValue
import MorassTwoChangeBridge

/-! # Keeping both marked sources after the first move

The intermediate mark is obtained by transport along the very leg that
realizes the first comparison. It is retained under later tower extensions.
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

set_predicate TwinStart_d / morassTwoTwinStart_m (D U i j x y z r f g p q s) in M :=
  ⟪y ∈ r ∧ Pt_d(U,i,z) ∧ Pt_d(U,j,r) ∧
    ∃ m d u, SingleWitness_d(D,U,i,j,x,y,m,d) ∧ RangeBound_d(D,y,d) ∧
      MarkChange_d(s,f,g,d) ∧ PointGraph_d(D,z,r,m,u) ∧ Product_d(p,u,q)⟫

theoremₛ ChangeBridge_d.carry (first : ChangeBridge_d (pairs Z) κ D U i a x f β s E V j y g)
    (ok : M.IsOrdinal κ) (src : Tower_d (pairs Z) κ D N U H i a)
    (xz : M.mem x z) (za : M.mem z a) (mark : RowMark_d D z σ p) :
    ∃ r q, TwinStart_d E V i j x y z r f g p q s ∧ RowMark_d E r σ q := by
  obtain ⟨_,_,⟨_,_,_,mid,_⟩,keep,_,_,_,_,act,bd,ch⟩ := first
  have ctx := mid.upper ok
  have jh := mid.2.2.2.2.2.1.predecessor_mem
  obtain ⟨_,one⟩ := act.witness ctx jh
  obtain ⟨_,ci⟩ := src.2.2.2.2.2.2.2.1
  have site : Pt_d V i z := ⟨_,_,(keep.1 _ (.inl rfl) _ _).mpr ci,za⟩
  have zn := (src.upper ok).low.down src.2.1.predecessor_mem za
  obtain ⟨_,_,_,yr,v,h,p',m⟩ :=
    one.later ctx jh xz site (mark.copy (keep.copies src).1 zn)
  exact ⟨_,_,⟨yr,site,v,_,_,_,one,bd,ch,h,m⟩,p'⟩

theoremₛ TwinStart_d.copy (step : TwinStart_d D U i j x y z r f g p q s)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) :
    TwinStart_d E V i j x y z r f g p q s := by
  obtain ⟨yr,⟨_,_,ci,za⟩,⟨_,_,cj,rb⟩,_,_,_,one,⟨_,⟨_,_,c,l⟩,bd⟩,ch,h,m⟩ := step
  have ih := ctx.ord.transitive _ jh _ one.1.1
  have rn := ctx.low.down (ctx.bound _ jh _ _ cj) rb
  have zn := ctx.low.down (ctx.bound _ ih _ _ ci) za
  exact ⟨yr,⟨_,_,(up _ ih _ _).mpr ci,za⟩,⟨_,_,(up _ jh _ _).mpr cj,rb⟩,_,_,_,
    one.copy ctx jh low up,⟨_,⟨_,_,(low _ (ctx.low.down rn yr) _ _).mpr c,l⟩,bd⟩,
    ch,h.copy low zn rn,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

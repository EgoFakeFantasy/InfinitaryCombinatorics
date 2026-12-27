import MorassTwoTwinTail

/-! # Extending a rooted tower at two marked coordinates

The extension preserves the old tables and a bottom move. Both marked
comparisons are recorded with their actual composite witness.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TwinBridge_d / morassTwoTwinBridge_m
    (κ D U i a x z f p β γ s t F W k y w g q) in M using I :=
  ⟪i ∈ k ∧ a ∈ y ∧ y ∈ w ∧ TowerAt_d(κ,F,W,k) ∧ Keeps_d(D,U,i,F,W) ∧
    Pt_d(W,k,w) ∧ (∃ l ∈ k, BottomMove_d(W,i,l)) ∧
    RowMark_d(F,y,β,g) ∧ RowMark_d(F,w,γ,q) ∧ TwinChange_d(F,W,i,k,x,y,z,w,f,g,p,q,s,t)⟫

theoremₛ ChangeBridge_d.twin (first : ChangeBridge_d (pairs Z) κ D U i a x f β s E V j y g)
    (ok : M.IsOrdinal κ) (src : Tower_d (pairs Z) κ D N U H i a)
    (xz : M.mem x z) (za : M.mem z a) (mark : RowMark_d D z τ p)
    (mid : Tower_d (pairs Z) κ E K V L j b)
    (carry : TwinStart_d E V i j x y z r f g p h s) (mh : RowMark_d E r τ h)
    (last : ChangeBridge_d (pairs Z) κ E V j b r h γ t F W k w q) :
    TwinBridge_d (pairs Z) κ D U i a x z f p β γ s t F W k y w g q := by
  obtain ⟨ij,ay,tower,old,_,⟨l,lj,bm⟩,mg,_⟩ := first
  obtain ⟨jk,_,top,keep,pt,_,mq,act⟩ := last
  obtain ⟨_,_,_,dst,_⟩ := id top
  have jh := mid.2.2.2.2.2.1.predecessor_mem
  have kh := dst.2.2.2.2.2.1.predecessor_mem
  have ih := mid.2.2.2.2.1.transitive _ jh _ ij
  have lh := mid.2.2.2.2.1.transitive _ jh _ lj
  have v := mid.upper ok
  obtain ⟨_,_,cj,rb⟩ := carry.2.2.1
  have rn := v.low.down (v.bound _ jh _ _ cj) rb
  have yn := v.low.down rn carry.1
  have zn := (src.upper ok).low.down src.2.1.predecessor_mem za
  have all := old.compose keep tower (.inr ij)
  have cp := keep.copies mid
  have twin := (carry.copy v jh cp.1 cp.2).finish (dst.upper ok) kh xz
    (mark.copy (all.copies src).1 zn) (mh.copy cp.1 rn) act
  obtain ⟨_,_,_,_,_,_,_,_,_,_,gap⟩ := twin.level
  exact ⟨top.ord.transitive _ jk _ ij,ay,gap.2.1,top,all,pt,
    ⟨l,top.ord.transitive _ jk _ lj,bm.copy cp.2 ih lh⟩,mg.copy cp.1 yn,mq,twin⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

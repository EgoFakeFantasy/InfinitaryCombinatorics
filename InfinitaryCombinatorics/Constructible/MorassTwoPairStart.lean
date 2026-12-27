import InfinitaryCombinatorics.Constructible.MorassTwoForestStart
import InfinitaryCombinatorics.Constructible.MorassTwoClosedWindow
import MorassTwoPairLaw

/-! # Starting the two diagrams at arbitrary small widths

Place the first mark, then use the empty source at the bottom
of the tower to place the second strictly higher. The old mark
survives unchanged on the copied lower table.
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

variable {Γ : M.Domain}

theoremₛ rooted_pair (base : Base Z ω κ) (bk : M.mem β κ) (gk : M.mem γ κ) :
    ∃ D U i x f z p, TowerAt_d (pairs Z) κ D U i ∧ Rooted_d U κ ∧
      Pt_d U i x ∧ RowMark_d D x β f ∧ M.mem x z ∧ Pt_d U i z ∧ RowMark_d D z γ p := by
  obtain ⟨D,U,i,x,f,top,root,⟨_,_,c,xa⟩,mk⟩ := rooted_mark base bk
  obtain ⟨_,_,src,_⟩ := top.top c
  have old := (src.upper base.ord).low
  have root' := (Keeps_d.ident D U i).1.rooted root Z base.ord (top.small base.ord)
    src.2.2.2.2.1
  obtain ⟨_,ea,zero⟩ := src.bottom base
  obtain ⟨_,_,d⟩ := old.cell (old.down src.2.1.predecessor_mem ea)
  obtain ⟨_,_,_,_,_,_,az,next,keep,⟨_,_,l,zb⟩,_,pz,_⟩ :=
    src.change base root' ea ((base.ord.mem src.1).mem ea)
      gk ⟨_,_,d,Arrow_d.empty zero _⟩ (Arrow_d.empty zero _)
  obtain ⟨_,_,dst,_⟩ := next.top l
  have ob := base.ord.mem dst.1
  have xz := (ob.mem zb).transitive _ az _ xa
  exact ⟨_,_,_,_,_,_,_,next,keep.1.rooted root Z base.ord (top.small base.ord) base.ord,
    ⟨_,_,l,ob.transitive _ zb _ xz⟩,mk.copy (keep.copies src).1
      (old.down src.2.1.predecessor_mem xa),xz,⟨_,_,l,zb⟩,pz⟩

theoremₛ OrdinalPlan_d.initial_pair (one : OrdinalPlan_d κ Γ B)
    (two : OrdinalPlan_d κ Γ C) (base : Base Z ω κ) :
    ∃ a, InitialPair_d (pairs Z) κ B C Γ a := by
  by_cases ne : ∃ e, M.mem e Γ ∧ ∀ t, ¬ M.mem t e
  · obtain ⟨e,eg,zero⟩ := ne
    obtain ⟨_,_,c⟩ := one.rows.cell eg
    obtain ⟨_,_,d⟩ := two.rows.cell eg
    obtain ⟨D,U,i,x,f,z,p,top,root,pt,m,xz,zt,n⟩ :=
      rooted_pair base (one.small eg c) (two.small eg d)
    obtain ⟨a,k⟩ := pair_code Z D U i x f z p
    refine ⟨a,?_⟩
    intro l lg u
    have le := Z.1.eq_of_same_members l e fun t =>
      ⟨fun r => (u t r).elim,fun r => (zero t r).elim⟩
    subst l
    exact ⟨_,_,_,_,_,_,_,k,⟨top,root,pt,fun _ _ v => (one.rows.eq eg c v).1 ▸ m⟩,
      xz,zt,fun _ _ v => (two.rows.eq eg d v).1 ▸ n⟩
  exact ⟨B,fun _ m z => (ne ⟨_,m,z⟩).elim⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoPairUnion

/-! # A single set of times for both cofinal motions

The projected domains coincide since every entry comes from one
paired record. Thus each comparison of selected times retrieves
both of its original sites.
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

structure PairIndex (Z : M.Models ZF) (κ B C P Γ R S X Y H E N T J L W : M.Domain) : Prop
    extends PairUnion Z κ B C P Γ R S X Y H E N T where
  first : SiteIndex Z κ X R Γ H E N T J L
  second : SiteIndex Z κ Y S Γ H E N T J W

theoremₛ PairUnion.index (ctx : PairUnion Z κ B C P Γ R S X Y H E N T) :
    ∃ J L W, PairIndex Z κ B C P Γ R S X Y H E N T J L W := by
  obtain ⟨J,L,a⟩ := ctx.fstUnion.index
  obtain ⟨K,W,b⟩ := ctx.sndUnion.index
  have same : J = K := by
    apply Z.1.eq_of_same_members
    intro i
    refine (a.selected i).trans (Iff.trans ?_ (b.selected i).symm)
    constructor
    · rintro ⟨_,_,_,_,_,v⟩
      obtain ⟨_,_,p⟩ := (ctx.left _ _ _ _ _ _).mp v
      exact ⟨_,_,_,_,_,ctx.upper p⟩
    rintro ⟨_,_,_,_,_,v⟩
    obtain ⟨_,_,p⟩ := (ctx.right _ _ _ _ _ _).mp v
    exact ⟨_,_,_,_,_,ctx.lower p⟩
  subst K
  exact ⟨J,L,W,ctx,a,b⟩

namespace PairIndex
variable (ctx : PairIndex Z κ B C P Γ R S X Y H E N T J L W)
include ctx

theoremₛ read (ix : Rd_entry_d i x L) :
    ∃ l D U f z p, PairAt_d P l D U i x f z p := by
  obtain ⟨_,_,_,_,v⟩ := (ctx.first.entry _ _).mp ix
  obtain ⟨_,_,p⟩ := (ctx.left _ _ _ _ _ _).mp v
  exact ⟨_,_,_,_,_,_,p⟩

theoremₛ hit (s : PairAt_d P l D U i x f z p) :
    Rd_entry_d i x L ∧ Rd_entry_d i z W :=
  ⟨ctx.first.hit (ctx.lower s),ctx.second.hit (ctx.upper s)⟩

theoremₛ shift (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C) (sub : M.MemberSubset Γ Λ) :
    TwinShift_d T H N J L W := by
  refine ⟨ctx.first.climb,ctx.second.arrow,?_⟩
  intro i j x y z w ix jy iz jw ij
  obtain ⟨_,_,_,_,_,_,a⟩ := ctx.read ix
  obtain ⟨_,_,_,_,_,_,b⟩ := ctx.read jy
  obtain rfl := ctx.second.arrow.eq iz (ctx.hit a).2
  obtain rfl := ctx.second.arrow.eq jw (ctx.hit b).2
  have lh := (ctx.first.strict (ctx.lower a) (ctx.lower b)).mpr ij
  have hl := sub _ (b.index ctx.seq)
  obtain ⟨_,s⟩ := one.leg hl lh
  obtain ⟨_,t⟩ := two.leg hl lh
  exact (ctx.record a b s t).link

end PairIndex

end InfinitaryCombinatorics.Jensen.MorassTwo

import MorassTwoCrownMarks
import MorassTwoPivotLaw

/-! # A closed pair of marked rows above an open tower

Recover the original two tables below the two cuts. The new lower
coordinate is exactly the supremum of previous heights. The second
coordinate and the pair of limit marks are internal witnesses.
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
set_predicate TwinLimit_d / morassTwoTwinLimit_m
    (κ D N U H P Q A B δ γ F T ξ g h) in M using I :=
  ⟪TowerAt_d(κ,F,T,H) ∧ N ∈ ξ ∧ Pt_d(T,H,ξ) ∧ Copies_d(N,D,F) ∧ Copies_d(H,U,T) ∧
    CrownMarks_d(F,T,H,N,ξ,P,Q,A,B,δ,γ,g,h)⟫

theoremₛ TwinFront_d.finish (fr : TwinFront_d (pairs Z) κ D N U H J P Q L V θ ξ R K p q)
    (ok : M.IsOrdinal κ) (cof : CofinalRows_d U H N)
    (marks : TwinMarked_d D N U H J P Q A B δ γ)
    (left : MarksOnto_d P A δ) (right : MarksOnto_d Q B γ)
    (lift : SmallLift_d (pairs Z) κ D U V H θ G L Y E C F T) :
    ∃ g h, TwinLimit_d (pairs Z) κ D N U H P Q A B δ γ F T ξ g h := by
  obtain ⟨g,h,m⟩ := fr.close marks.1 marks.2.1 marks.2.2.1 left right lift
  obtain ⟨_,add⟩ := lift.2.2.1.1
  have proj := (projectionAt_iff Z).mp fr.1.1
  have back := lift.2.1.copy Z proj.target
  obtain ⟨_,nx,xt,_⟩ := fr.2.2.2
  refine ⟨g,h,lift.2.2.2.2.at_index ok,nx,⟨θ,_,add.last,xt⟩,?_,add.1,m⟩
  intro y yn w A
  have old : OldLevel_d U H y := cof.2 _ yn
  have yt := proj.target.transitive _ xt _ ((proj.target.mem xt).transitive _ nx _ yn)
  exact (back.same _ yt _ _).trans (lift.1.2.2.2.2.2.2 _ old _ _)

end InfinitaryCombinatorics.Jensen.MorassTwo

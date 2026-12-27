import MorassTwoSplitIndex
import MorassTwoProjectTriangles

/-! # Exact projection of the new pair of branches

Over the shifted branch the old entrance can be prescribed freely.
All left branches have the inclusion as level graph. The shifted graph
is rigid even though its action on points depends on the entrance.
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


def Matches (M : Structure.{u}) (T V i j a b : M.Domain) : Prop :=
  ∀ f, Map_d V i j f ↔ ∃ m, Leg_d T i j m ∧ LevelMap_d a b m f

theoremₛ Left_d.level_graph (left : Left_d E a b e n) (af : Arrow_d a b f)
    (fix : Fixed_d a f) : LevelMap_d a b n f := by
  refine ⟨af,?_⟩
  intro x y xy
  have xa := (af.fn.bound_l xy).1
  exact af.eq (fix _ xa) xy ▸ left.2.1.1 _ xa

theoremₛ TwoBranches.match_step (pair : TwoBranches M V j H c a b f g)
    (st : Stage Z V J) (hj : M.SuccessorOf H j) (hl : M.mem H J)
    (cj : Cell_d V j a A) (ch : Cell_d V H b B)
    (src : Cell_d U j a C) (next : M.SuccessorOf L H)
    (low : Stage Z E K) (dk : M.mem d K)
    (up : UpperSuccessor_d (pairs Z) κ E U H j a d m L T F)
    (rt : Right_d E a d c m) :
    d = b ∧ Matches M T V j H a b := by
  obtain ⟨add,s,leg,all,only,_⟩ := up
  have src' := (add.1 _ hj.predecessor_mem _ _).mpr src
  have row := s.row next.predecessor_mem add.last
  have em := row.map src' leg
  have od := s.ord next.predecessor_mem add.last
  obtain ⟨h,l⟩ := em.level_map Z pair.shift.oa od
  obtain ⟨rfl,rfl⟩ := (rt.shift Z pair.shift.oa od em l).unique pair.shift Z
  refine ⟨rfl,?_⟩
  have af := st.arrow hl cj ch pair.left
  intro w
  constructor
  · intro a₀
    rcases pair.only _ a₀ with rfl|rfl
    · obtain ⟨_,e⟩ := Initial.some_map low dk (rt.grows em)
      obtain ⟨_,r,left⟩ := all _ e
      exact ⟨_,r,left.level_graph af pair.fix⟩
    exact ⟨_,leg,l⟩
  rintro ⟨n,r,p⟩
  rcases only _ r with e|⟨_,left⟩
  · change n = m at e
    subst n
    exact p.unique Z em l ▸ pair.right
  exact p.unique Z (row.map src' r) (left.level_graph af pair.fix) ▸ pair.left

end InfinitaryCombinatorics.Jensen.MorassTwo

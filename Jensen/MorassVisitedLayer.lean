import MorassContinuousRun

/-! # Compatibility of the earlier visitors

Every later visitor contains the seed closure generated on a
visible earlier layer. Slicing it at a visited label recovers
the given visitor by uniqueness.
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

namespace VisitedLayer
variable (row : VisitedLayer Z ω A κ β X a Y α V N D R F t H)
include row

theoremₛ hull (H' : Hierarchy Z ω A) : ∃ m, Hull_d V D t a m m H ∧ Fix_d D t κ m a := by
  obtain ⟨_,_,_,_,_,_,m,l,_,g⟩ := row.visit.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := row.loc.unique H' l
  exact ⟨m,g.1,g.2.2.1⟩

theoremₛ contains_seed (arc : Archive Z ω T A)
    (ha : M.mem η α) (g : Layer_d (pairs Z) ω η G C) (b : Level_d A G C B W E)
    (gx : M.mem G X) (mg : M.MemberSubset m G) (mx : M.MemberSubset m X) :
    Contains_d B E a m m H ∧ ∀ z, M.mem z κ → M.mem z H → M.mem z a := by
  have gv := layer_inside g arc row.loc.1 row.loc.2.1 ha
  have gh := row.contains _ gv gx
  have mh : M.MemberSubset m H := fun z n =>
    row.contains _ ((arc.good row.loc.1).tr _ gv _ (mg _ n)) (mx _ n)
  obtain ⟨_,h,k⟩ := row.hull arc.hierarchy
  have cl := arc.hierarchy.down b row.loc.1 gv h.1 row.closed gh
  exact ⟨⟨h.2.1.1,mh,mh,cl⟩,h.fix_iff.mp k⟩

theoremₛ restrict (arc : Archive Z ω T A)
    (later : VisitedLayer Z ω A κ β X a Y γ U L B W E s J)
    (ag : M.mem α γ) : Slice_d J V H := by
  have aj := later.contains _ (later.loc.2.1 _ ag) row.ax
  obtain ⟨_,_,_,_,_,_,_,l,_,cut,k⟩ := later.visit.slice arc later.sm.2.1 ag aj row.sm
  obtain ⟨rfl,_⟩ := row.loc.unique arc.hierarchy l
  obtain rfl := row.visit.unique arc.hierarchy k
  exact cut

end VisitedLayer

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ lower_fixed : LowerFixed_d (pairs Z) ω A κ β X a := by
  intro G gx η hb C D R F g b _ m _ mg mx
  obtain ⟨_,_,_,_,_,_,_,H,ha,row⟩ := run.above hb
  exact ⟨H,row.contains_seed run.arc ha g b gx mg mx⟩

theoremₛ fixed : Fix_d B s κ p a :=
  run.toEnlargement.cmp.intermediate run.arc run.loc run.std run.sm run.wk run.kl
    run.ik run.dense.cofinal run.lt run.lower_fixed

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass

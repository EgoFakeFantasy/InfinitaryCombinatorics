import MorassExactSlice

/-! # The lower tests at the enlarged seed

Each test is read on a sufficiently late exact slice. The
cofinality used here is in the actual target ordinal.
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

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ branches : Branches_d (pairs Z) ω A κ β Y a := by
  have arc := run.arc
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z zb zy
    obtain ⟨_,_,_,_,_,_,_,_,za,row⟩ := run.above zb
    have cut := run.exact_slice row
    have zh := (slice_mem cut (row.loc.2.1 _ za)).mp zy
    obtain ⟨η,ha,m,d⟩ := row.visit.1.1.1 _ za zh
    exact ⟨η,run.sm.2.1.transitive _ row.ab _ ha,cut.left _ m,d⟩
  · intro η hb hy kh
    obtain ⟨_,_,_,_,_,_,_,_,ha,row⟩ := run.above hb
    have cut := run.exact_slice row
    have sub := sub_comp (row.sm.2.1.transitive _ ha) row.loc.2.1
    have d := row.visit.1.1.2 _ ha ((slice_mem cut (row.loc.2.1 _ ha)).mp hy) kh
    exact d.localize (fun _ m => (slice_mem cut (sub _ m)).symm)
  · intro η hb hy kh V N D R F v b
    obtain ⟨_,_,_,_,_,_,_,_,ha,row⟩ := run.above hb
    have cut := run.exact_slice row
    have hh := (slice_mem cut (row.loc.2.1 _ ha)).mp hy
    have vg := layer_inside v arc row.loc.1 row.loc.2.1 ha
    have sub := (arc.good row.loc.1).tr _ vg
    exact (row.visit.1.2.1 _ ha hh kh _ _ _ _ _ v b).localize arc b
      (fun _ m => (slice_mem cut (sub _ m)).symm) (cut.left _)
  intro α ab ay d
  obtain ⟨_,_,_,_,_,_,_,_,ag,row⟩ := run.above ab
  have cut := run.exact_slice row
  have ah := (slice_mem cut (row.loc.2.1 _ ag)).mp ay
  obtain ⟨V,N,D,R,F,t,m,K,l,u,vh,r,c⟩ := row.visit.1.2.2 _ ag ah d
  have sub := (arc.good row.loc.1).tr _ (cut.right _ vh)
  have eq : Slice_d Y V K := fun z => (r z).trans
    ⟨fun m => ⟨cut.left _ m.1,m.2⟩,fun m => ⟨(slice_mem cut (sub _ m.2)).mp m.1,m.2⟩⟩
  exact ⟨_,_,_,_,_,_,_,_,l,u,cut.left _ vh,eq,c⟩

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass

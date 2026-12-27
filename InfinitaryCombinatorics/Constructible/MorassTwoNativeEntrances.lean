import InfinitaryCombinatorics.Constructible.MorassTwoAllEntrances
import InfinitaryCombinatorics.Constructible.MorassTwoCutWitness

/-! # Drawing an entrance with prescribed gaps

The same internal code X is used on both sides. Its members become
precisely the gaps of the designated native entrance, and the witness
can be read back before taking any further tower extension.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Coordinates
variable (E : Coordinates M)
variable {κ D₀ N₀ U₀ H₀ j a i X : M.Domain}

theorem NativeCutWitness.extend_all {w F N W R k l b c t n : M.Domain}
    (base : Base E.zf w κ) (src : E.NativeTower κ D₀ N₀ U₀ H₀ j a) (ia : M.mem i a)
    (cw : E.NativeCutWitness κ D₀ U₀ j a i X F N W R k l b c t n) :
    ∀ P, ∃ G T, TowerExtension_d (pairs E.zf) κ P F W l G T :=
  ((E.cut_witness_iff base.ord src ia).mpr cw).2.2.1.extend_all base

theorem NativeTower.all_entrances {w : M.Domain} (base : Base E.zf w κ)
    (src : E.NativeTower κ D₀ N₀ U₀ H₀ j a) (root : Rooted_d U₀ H₀)
    (ia : M.mem i a) (lab : EntranceLabels_d D₀ i X) :
    ∃ F N W R k l b c t n, E.NativeCutWitness κ D₀ U₀ j a i X F N W R k l b c t n ∧
      ∀ P, ∃ G T, TowerExtension_d (pairs E.zf) κ P F W l G T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := ((E.tower_iff base.ord).mpr src).all_entrances base root ia lab
  have cw := (E.cut_witness_iff base.ord src ia).mp d
  exact ⟨_,_,_,_,_,_,_,_,_,_,cw,NativeCutWitness.extend_all E base src ia cw⟩

end Coordinates
end InfinitaryCombinatorics.Constructible

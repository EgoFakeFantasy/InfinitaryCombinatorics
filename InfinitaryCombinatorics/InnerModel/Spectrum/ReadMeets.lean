import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteFilter
import InfinitaryCombinatorics.InnerModel.Spectrum.ReadUltra

/-! # Reading arbitrary small families of filter members -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products
variable {X : Type u} {A : V.{u}.Domain} (e : Presents X A)

def filterPresentation (D : Filter X) :
    Presents {S : Set X | S ∈ D} (filterCode e D) where
  code s := e.ofSet s.val
  inj := by
    intro S T eq
    change e.ofSet S.val = e.ofSet T.val at eq
    exact Subtype.ext (Subset.antisymm
      ((subset_iff e).mp (by rw [eq]; exact fun _ h => h))
      ((subset_iff e).mp (by rw [eq]; exact fun _ h => h)))
  mem := mem_collect _

theorem meets_iff {σ : Cardinal.{u}} {J : SetIdeal X} :
    Meets (pairs zf) (ordinals.val σ.ord) (filterCode e (SetIdeal.dual J)) ↔
      SetIdeal.CompleteBelow J σ := by
  let D := SetIdeal.dual J
  let u := filterPresentation e D
  rw [SetIdeal.complete_dual_iff]
  constructor
  · intro closed T small f hf
    obtain ⟨t⟩ := presentType T
    let g : T → {S : Set X | S ∈ D} := fun i => ⟨f i, hf i⟩
    obtain ⟨Y, large, meet⟩ := closed _ _ (t.smaller_iff.mpr small) (t.mapFunction u g)
    obtain ⟨B, big, rfl⟩ := (inFilter e D Y).mp large
    exact Filter.mem_of_superset big (subset_iInter fun i =>
      (subset_iff e).mp (meet _ _ (t.mapEntry u g i)))
  intro closed T R small fn
  obtain ⟨ι, ⟨t⟩⟩ := present T
  obtain ⟨g, rfl⟩ := t.mapCode_read u fn
  let f := fun i => (g i).val
  have big := closed (t.smaller_iff.mp small) f (fun i => (g i).property)
  refine ⟨_, (memberCode e D _).mpr big, ?_⟩
  intro i B ib
  obtain ⟨j, rfl⟩ := (t.mem _).mp (fn.input_mem_of_pairMember ib)
  rw [fn.1.2 _ _ _ ib (t.mapEntry u g j)]
  exact (subset_iff e).mpr (iInter_subset f j)

end InfinitaryCombinatorics.DoddJensen.Spectrum

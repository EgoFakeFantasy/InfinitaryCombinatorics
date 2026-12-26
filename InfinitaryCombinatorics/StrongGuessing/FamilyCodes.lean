import InfinitaryCombinatorics.Constructible.DiamondPlusTests
import InfinitaryCombinatorics.Constructible.DiamondInL
import InfinitaryCombinatorics.Constructible.GraphUniverse.Families

/-! # Codes of families of guesses in the full graph universe

Use the same presentations of families as in the covering proofs.
In particular an index i presents precisely its strict initial
segment, including the empty one.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

open YesMetaZFC.Model.SmallGraph InfinitaryCombinatorics.DoddJensen
namespace Universe
variable {θ α : Ordinal.{u}} {κ : Cardinal.{u}} {d : θ.ToType → Set (Set θ.ToType)}


abbrev initialPresentation (i : θ.ToType) := beforePoint i

theorem family_code (A : Set (Set θ.ToType)) : ordinals.FamilyAt θ (family A) := by
  intro y m
  obtain ⟨Y,_,rfl⟩ := (mem_family _ _).mp m
  exact inOrdinal Y

theorem row_family (A : Set (Set θ.ToType)) : ordinals.familyRow θ (family A) = A := by
  ext Y
  constructor
  · rintro ⟨y,m,r⟩
    obtain ⟨W,w,rfl⟩ := (mem_family _ _).mp m
    rw [row_subset] at r
    exact r ▸ w
  exact fun m => ⟨_,(mem_family _ _).mpr ⟨Y,m,rfl⟩,row_subset _⟩

theorem width_iff (i : θ.ToType) (A : Set (Set θ.ToType)) :
    ordinals.HasWidth i A ↔ #A ≤ #(Iio i) := by
  rw [← (familyPresentation A).le_iff (initialPresentation i)]
  constructor
  · rintro ⟨B,b,r,h⟩
    exact ordinals.family_unique b (family_code A) (r.trans (row_family A).symm) ▸ h
  exact fun h => ⟨_,family_code A,row_family A,h⟩

def familySequence (d : θ.ToType → Set (Set θ.ToType)) : SG_set.{u} :=
  graph (fun i : θ.ToType => ordinals.point i) (fun i => family (d i))

theorem family_graph (d : θ.ToType → Set (Set θ.ToType)) :
    ∃ P F, ordinals.FamilyGraph d (familySequence d) P F := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf (ordinals.val θ)
  obtain ⟨F,fam⟩ := ZF.exists_powerSet zf P
  let dom := Presents.ordinal θ
  have bound (i : θ.ToType) : V.mem (family (d i)) F :=
    (fam _).mpr (fun y m => (pow _).mpr (family_code _ y m))
  refine ⟨P,F,pow,fam,function dom.inj dom.mem bound,?_⟩
  intro i A e
  obtain ⟨j,t,rfl⟩ := (entry (fun i : θ.ToType => ordinals.point i) (fun i => family (d i)) _ _).mp e
  obtain rfl := ordinals.point_inj t
  exact row_family _

theorem full_family_graph (d : θ.ToType → Set (Set θ.ToType)) : ordinals.HasFamilies d :=
  ⟨_,family_graph d⟩

theorem full_diamondPlus_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] [Nonempty θ.ToType] :
    DiamondPlus.Exists_d (pairs zf) (ordinals.val θ) ↔ DiamondPlusOn (univ : Set θ.ToType) :=
  (ordinals.diamondPlus_iff θ).trans (FamilyDiamondRelative.plus_iff
    full_subset full_family_graph width_iff)

theorem full_diamondStar_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] [Nonempty θ.ToType] :
    DiamondPlus.Star_d (pairs zf) (ordinals.val θ) ↔ DiamondStarOn (univ : Set θ.ToType) :=
  (ordinals.diamondStar_iff θ).trans (FamilyDiamondRelative.star_iff
    full_subset full_family_graph width_iff)

end Universe

end InfinitaryCombinatorics.Constructible

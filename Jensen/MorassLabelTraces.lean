import MorassPatches

/-! # Projecting a label onto its rows

Use separation inside a single bounded product to construct all
traces. Exact membership, including the exclusion of non-pairs,
gives uniqueness of the trace as a set.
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

set_predicate LabelTrace_d / labelTrace_m (R t A) in M :=
  ⟪∀ z, z ∈ A ↔ ∃ i x, kpair_sat_l(z,i,x) ∧ Places_d(R,t,i,x)⟫

theoremₛ LabelTrace_d.read (a : LabelTrace_d R t A) (Z : M.Models ZF) :
    Rd_entry_d i x A ↔ Places_d R t i x := by
  constructor
  · rintro ⟨z,e,m⟩
    obtain ⟨_,_,k,p⟩ := (a z).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e k
    exact p
  intro p
  obtain ⟨z,k⟩ := (pairs Z).total i x
  exact ⟨z,k,(a z).mpr ⟨i,x,k,p⟩⟩

theoremₛ LabelTrace_d.eq (a : LabelTrace_d R t A) (b : LabelTrace_d R t B)
    (Z : M.Models ZF) : A = B :=
  Z.1.eq_of_same_members A B fun z => (a z).trans (b z).symm

namespace Patches_d
variable (patches : Patches_d D h R S) (ctx : Stage Z D h)
include patches ctx

theoremₛ traces : ∃ U, (∀ t, M.mem t S → ∃ A, M.mem A U ∧ LabelTrace_d R t A) ∧
    ∀ A, M.mem A U → ∃ t, M.mem t S ∧ LabelTrace_d R t A := by
  let I := pairs Z
  obtain ⟨W,b⟩ := path_bound Z D
  obtainₛ C, cart := ⟪h × W⟫ using I
  obtainₛ V, pow := ⟪𝒫(C)⟫
  obtainₛ U, read := ⟪A ∈ V | ∃ t ∈ S, LabelTrace_d(R,t,A)⟫
  refine ⟨U,?_,fun A m => ((read A).mp m).2⟩
  intro t mt
  obtainₛ A, cut := ⟪z ∈ C | ∃ i x, kpair_sat_l(z,i,x) ∧ Places_d(R,t,i,x)⟫
  have a : LabelTrace_d R t A := by
    intro z
    refine (cut z).trans ⟨And.right,?_⟩
    rintro ⟨i,x,e,p⟩
    obtain ⟨ih,pt⟩ := patches.source ctx p
    exact ⟨(cart z).mpr ⟨i,ih,x,b i x pt,e⟩,i,x,e,p⟩
  exact ⟨A,(read A).mpr ⟨(pow A).mpr fun z m => ((cut z).mp m).1,t,mt,a⟩,a⟩

theoremₛ prescription (mt : M.mem t S) (a : LabelTrace_d R t A) :
    Prescription_d D h A := by
  refine ⟨fun _ _ p => patches.source ctx ((a.read Z).mp p),?_,
    fun _ _ _ _ l p q => patches.linked ctx l ((a.read Z).mp p) ((a.read Z).mp q)⟩
  intro l lh
  obtain ⟨_,_,_,e,m⟩ := patches.1 _ mt
  obtain ⟨j,G,lj,n,_,_,c⟩ := patches.higher_patch ctx e lh
  obtain ⟨y,_,d⟩ := c _ _ m
  exact ⟨j,lj,y,(a.read Z).mpr ⟨G,n,d⟩⟩

end Patches_d

end InfinitaryCombinatorics.Jensen.Morass

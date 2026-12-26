import InfinitaryCombinatorics.InnerModel.Guessing.NativeOrdinal
import InfinitaryCombinatorics.InnerModel.Guessing.NativePoints

/-! # Translating the club, the multiples and the entire row graph

Read all entries, including unused ones. For writing, the graph has
domain exactly the club. No conditions are imposed on native rows
outside that domain.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

theorem multiple_iff (j : α.ToType) :
    Multiple (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.point j) ↔
      ℵ₀ ≤ #(Iio j) ∧ ∃ ξ : Ordinal.{u}, typein LT.lt j = (#(Iio j)).ord * ξ := by
  have card (ρ : Cardinal.{u}) :
      V.Equinumerous (pairs zf) (ordinals.point j) (ordinals.val ρ.ord) ↔ #(Iio j) = ρ := by
    rw [(beforePoint j).equinumerous_iff (Presents.ordinal _),mk_ord_toType]
  constructor
  · rintro ⟨a,b,inf,eq,bo,mul⟩
    obtain ⟨ρ,rfl⟩ := initial inf.1
    obtain ⟨ξ,rfl⟩ := all_ordinals bo
    obtain rfl := (card ρ).mp eq
    obtain ⟨_,_,unique⟩ := ZF.ordinalMultiplication_existsUnique zf (pairs zf)
      (ordinals.val (#(Iio j)).ord) (ordinals.ordinal ξ)
    exact ⟨omega_infinite_iff.mp inf,ξ,ordinals.injective
      ((unique _ mul).trans (unique _ (ordinal_mul ordinals _ _)).symm)⟩
  rintro ⟨inf,ξ,e⟩
  refine ⟨_,_,omega_infinite_iff.mpr inf,(card _).mpr rfl,ordinals.ordinal ξ,?_⟩
  change V.IsOrdinalMultiplication (pairs zf) (ordinals.val (typein LT.lt j)) _ _
  rw [e]
  exact ordinal_mul ordinals _ _

theorem family_subset_iff {P Q : Set (Set α.ToType)} :
    V.MemberSubset (family P) (family Q) ↔ P ⊆ Q := by
  constructor
  · intro h T ht
    obtain ⟨U,hu,e⟩ := (mem_family Q _).mp (h _ ((mem_family P _).mpr ⟨T,ht,rfl⟩))
    exact (subset_inj e).symm ▸ hu
  intro h z m
  obtain ⟨T,ht,rfl⟩ := (mem_family P _).mp m
  exact (mem_family Q _).mpr ⟨T,h ht,rfl⟩

def ReadsRows (E : Set (Point μ)) (P : Point μ → Set (Set (Point μ))) (F : V.{u}.Domain) :=
  ∀ i ∈ E, V.PairMember (pairs zf) (ordinals.point i) (family (P i)) F

variable {E : Set (Point μ)} {P : Point μ → Set (Set (Point μ))} {F : V.{u}.Domain}

theorem read_rows (rows : Rows (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
    (ordinals.val μ.ord) (subset E) F) :
    ∃ P, ReadsRows E P F := by
  obtain ⟨_,fn⟩ := rows.1
  have get (i : Point μ) : ∃ Q : Set (Set (Point μ)), i ∈ E →
      V.PairMember (pairs zf) (ordinals.point i) (family Q) F := by
    by_cases hi : i ∈ E
    · obtain ⟨D,_,entry⟩ := fn.2.2 _ ((point_subset_iff i E).mpr hi)
      have eq := family_read (θ := μ.ord) (F := D) (fun t m z h =>
        ordinals.transitive _ _ (ordinals.point_mem i) z (((rows.2.1 _ _ entry).2 t m).1 z h))
      exact ⟨{T | V.mem (subset T) D},fun _ => by rw [eq]; exact entry⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose P h using get
  exact ⟨P,h⟩

theorem row_eq (rows : Rows (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
    (ordinals.val μ.ord) (subset E) F) (read : ReadsRows E P F)
    {i : Point μ} {D : V.{u}.Domain}
    (edge : V.PairMember (pairs zf) (ordinals.point i) D F) : D = family (P i) := by
  obtain ⟨_,fn⟩ := rows.1
  have hi := (point_subset_iff i E).mp (fn.input_mem_of_pairMember edge)
  exact fn.1.2 _ _ _ edge (read i hi)

theorem write_rows (g : Guesses μ κ E P) :
    ∃ F, Rows (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val μ.ord) (subset E) F ∧ ReadsRows E P F := by
  let a := setPresentation E
  let f := fun i : E => family (P i.val)
  let F := graph a.code f
  have fn : V.IsSetFunctionFromTo (pairs zf) F (subset E) (collect f) :=
    fn0_function_l (ZF.modelsKP zf) (Universe.function (g := f) a.inj a.mem
      (fun i => (mem_collect f _).mpr ⟨i,rfl⟩))
  refine ⟨F,⟨⟨_,fn⟩,?_,?_⟩,?_⟩
  · intro x Q edge
    obtain ⟨i,rfl,rfl⟩ := (entry a.code f _ _).mp edge
    refine ⟨(below_size_iff (familyPresentation (P i.val)) μ).mpr (g.width _ i.property),?_⟩
    intro z m
    obtain ⟨T,hT,rfl⟩ := (mem_family (P i.val) _).mp m
    exact (table_iff i.val T).mpr (g.table _ i.property T hT)
  · intro x y Q D left right lt
    obtain ⟨i,rfl,rfl⟩ := (entry a.code f _ _).mp left
    obtain ⟨j,rfl,rfl⟩ := (entry a.code f _ _).mp right
    exact family_subset_iff.mpr (g.mono _ i.property _ j.property (ordinals.point_lt.mp lt))
  intro i hi
  exact (entry a.code f _ _).mpr ⟨⟨i,hi⟩,rfl,rfl⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

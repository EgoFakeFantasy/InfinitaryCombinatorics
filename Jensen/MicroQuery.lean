import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import FineWitness
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral

/-! # The bounded queries at one successor

The first three names read an old element, the whole preceding
level, and its ordinal height. The remaining names scan the same
level for members of a rudimentary output. Truncation is essential.
Even when the whole output would introduce new grandchildren, this
step adds only subsets of the preceding level. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

/-- The binary part of the rudimentary basis. Ordered pairs, triples
and adjunction are built from pairing and union. -/
def operation : Fin 10 → Rd_sym
  | 0 => .pair
  | 1 => .diff
  | 2 => .prod
  | 3 => .mid
  | 4 => .last
  | 5 => .union
  | 6 => .range
  | 7 => .mem
  | 8 => .fibers
  | 9 => .fiber

variable (hE : Extensional M) in
set_predicate Query_d / query_m (i x y z) in M using hE :=
  ⟪(num_sat_l[0] (i) ∧ z ∈ x) ∨ num_sat_l[1] (i) ∨
    (num_sat_l[2] (i) ∧ Formula.satisfies_isOrdinal_iff(z)) ∨
    ¬ (⋀ᶠ a : 10, ¬ (num_sat_l[a.val + 3] (i) ∧ rd_mem_sat_l[operation a] (x,y,y,z)))⟫

theoremₛ query_iff : Query_d i x y z ↔
    (Num_d 0 i ∧ M.mem z x) ∨ Num_d 1 i ∨ (Num_d 2 i ∧ M.IsOrdinal z) ∨
      ∃ a : Fin 10, Num_d (a.val + 3) i ∧ Rd_mem_d (operation a) x y y z := by
  classical
  unfold Query_d
  refine or_congr Iff.rfl ?_
  refine or_congr Iff.rfl ?_
  refine or_congr Iff.rfl ?_
  exact ⟨fun h => Classical.byContradiction fun n => h fun a p => n ⟨a,p⟩,
    fun ⟨a,p⟩ h => h a p⟩

set_predicate Draw_d / draw_m (U i x y w) in M :=
  ⟪∀ z, z ∈ w ↔ z ∈ U ∧ Query_d(i,x,y,z)⟫

set_predicate Name_d / name_m (U w i x y) in M :=
  ⟪i ∈ U ∧ x ∈ U ∧ y ∈ U ∧ Draw_d(U,i,x,y,w)⟫

set_predicate Next_d / next_m (U V) in M :=
  ⟪∀ w, w ∈ V ↔ ∃ i x y, Name_d(U,w,i,x,y)⟫


end InfinitaryCombinatorics.Jensen.Fine

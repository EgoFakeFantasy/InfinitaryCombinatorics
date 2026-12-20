import InfinitaryCombinatorics.InnerModel.Tables.DominatingCofinality
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # Finite tables in an arbitrary model of ZFC

D is the power set of κ. A table assigns a finite subset of κ to each
n ∈ ω, and the order is inclusion at every n, with no exceptions.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Row / row_m (w D T) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(T,w,D) ∧
    ∀ n A, Formula.satisfies_orderedPairMem_iff(n,A,T) → Finite_d(w,A)⟫

set_predicate RowLe / rowLe_m (R S) in M using I :=
  ⟪∀ n A B, Formula.satisfies_orderedPairMem_iff(n,A,R) →
    Formula.satisfies_orderedPairMem_iff(n,B,S) → A ⊆ B⟫

set_predicate RowBase / rowBase_m (w D F) in M using I :=
  ⟪(∀ S ∈ F, Row(w,D,S)) ∧ ∀ R, Row(w,D,R) → ∃ S ∈ F, RowLe(R,S)⟫

set_predicate RowBound / rowBound_m (w D t) in M using I :=
  ⟪∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,t) ∧ RowBase(w,D,F)⟫

set_predicate Total / total_m (T Y) in M using I :=
  ⟪∀ x, x ∈ Y ↔ ∃ i A, Formula.satisfies_orderedPairMem_iff(i,A,T) ∧ x ∈ A⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ D T : M.Domain}

theoremₛ support_exists (hw : M.IsOmega w) (pow : M.IsPowerSetOf D κ) (row : Row I w D T) :
    ∃ Y, Total I T Y ∧ M.MemberSubset Y κ ∧ M.CardinalLessOrEqual I Y w := by
  obtainₛ L, ran := ⟪ranₛ(T)⟫ via Z, row.1
  obtainₛ Y, un := ⟪⋃L⟫ via Z
  have spec : Total I T Y := by
    intro x
    rw [un x]
    constructor
    · rintro ⟨A, al, xa⟩
      obtain_dep ⟨i, ia⟩ := (ran A).mp al
      exact ⟨i, A, ia, xa⟩
    rintro ⟨i, A, ia, xa⟩
    exact ⟨A, (ran A).mpr ⟨i, ia⟩, xa⟩
  refine ⟨Y, spec, ?_, ZFC.countable_union_l I C hw (ZF.range_size_l I Z (hw.isOrdinal K)
    (ZF.exists_inclusionInjection Z I (source := w) (fun _ h => h)) row.1 ran) un ?_⟩
  · intro x xy
    obtain_dep ⟨i, A, ia, xa⟩ := (spec x).mp xy
    exact (pow A).mp (row.1.output_mem_of_pairMember ia) x xa
  intro A al
  obtain_dep ⟨i, ia⟩ := (ran A).mp al
  exact ZF.finite_countable_l I Z hw (row.2 i A ia)

/-- One application of internal Collection and Choice, retaining exact
range and size, for each definable transformation on the tables. -/
theoremₛ map_family {B t : M.Domain} (ord : M.IsOrdinal t)
    (size : M.CardinalLessOrEqual I B t) {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x B → ∃ y, φ.denote ρ x y) :
    ∃ G, M.CardinalLessOrEqual I G t ∧
      (∀ y, M.mem y G → ∃ x, M.mem x B ∧ φ.denote ρ x y) ∧
      ∀ x, M.mem x B → ∃ y, M.mem y G ∧ φ.denote ρ x y := by
  obtain_dep ⟨_, H, fn, pick⟩ := ZFC.collect_choice_l I C φ ρ B total
  obtainₛ G, ran := ⟪ranₛ(H)⟫ via Z, fn
  refine ⟨G, ZF.range_size_l I Z ord size fn ran, ?_, ?_⟩
  · intro y yg
    obtain_dep ⟨x, xy⟩ := (ran y).mp yg
    exact ⟨x, fn.input_mem_of_pairMember xy, pick x y xy⟩
  intro x xb
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x xb
  exact ⟨y, (ran y).mpr ⟨x, xy⟩, pick x y xy⟩

end InfinitaryCombinatorics.DoddJensen.Tables

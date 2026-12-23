import Formalizations.UniversalNull.CoverCoding

/-! A Haar-small family and a family of universal nulls have null
intersection of their unions at the indicated index sizes. The second
cover may in particular consist of singletons. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

universe v
variable {M : Type u} {N : Type v} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

def RealFamily.intersect (X Y : RealFamily M) : RealFamily M where
  val x := X.val x ⊓ Y.val x
  change x y := le_inf
    ((inf_le_inf_left _ inf_le_left).trans (X.change x y))
    ((inf_le_inf_left _ inf_le_right).trans (Y.change x y))

theorem set_covered_null {X : CoverIndex → RealFamily SetAlgebra}
    {Y : Set ℕ → RealFamily SetAlgebra} {b : SetAlgebra}
    (u : ∀ i, (X i).CutNull b)
    (k : ∀ i, (Y i).NullAt (WindowBound.constant SetAlgebra cantorHaar) b)
    (h : ∀ y, b ⊓ (RealFamily.union Y).val y ≤ (RealFamily.union X).val y) :
    (RealFamily.union Y).NullAt (WindowBound.constant SetAlgebra cantorHaar) b := by
  letI : NoAtoms cantorHaar := fairLaw.diffuse
  let e := codedCompletion fairLaw SetOrder
  let f : Label.{0} ≃ Set ℕ := Equiv.ulift
  have z := (small_wide fairLaw).covered_null (small_enough fairLaw) cover_size.le
    (X := fun j => (X j).rename e.symm)
    (Y := fun i => ((Y ∘ f) i).rename e.symm)
    (B := e.symm b) (b₀ := ordinaryBound fairLaw SetOrder)
    (WindowBound.constant_diffuse _ cantorHaar) (fun i => RealFamily.rename_cut e.symm (u i))
    (fun i => RealFamily.rename_haar e.symm (k (f i))) (by
      intro y
      rw [← RealFamily.rename_union,← RealFamily.rename_union,RealFamily.union_comp _ f.surjective]
      exact (InfHomClass.map_inf e.symm _ _).ge.trans (e.symm.monotone (h (e ∘ y))))
  rw [← RealFamily.rename_union,RealFamily.union_comp _ f.surjective] at z
  have w := RealFamily.rename_haar e z
  have inv : ((RealFamily.union Y).rename e.symm).rename e = RealFamily.union Y :=
    RealFamily.rename_inv e.symm _
  rwa [inv,e.apply_symm_apply] at w

theorem set_small_intersection {X : CoverIndex → RealFamily SetAlgebra}
    {Y : Set ℕ → RealFamily SetAlgebra} {b : SetAlgebra}
    (u : ∀ i, (X i).CutNull b)
    (k : ∀ i, (Y i).NullAt (WindowBound.constant SetAlgebra cantorHaar) b)
    {A : RealFamily SetAlgebra}
    (small : ∀ y, b ⊓ A.val y ≤ (RealFamily.union X).val y)
    (covered : ∀ y, b ⊓ A.val y ≤ (RealFamily.union Y).val y) :
    A.NullAt (WindowBound.constant SetAlgebra cantorHaar) b := by
  let H (i) := A.intersect (Y i)
  have n (i) : (H i).NullAt (WindowBound.constant SetAlgebra cantorHaar) b := by
    obtain ⟨T,t,d⟩ := k i
    exact ⟨T,t,fun y => (inf_le_inf_left _ inf_le_right).trans (d y)⟩
  have r (y) : (RealFamily.union H).val y = A.val y ⊓ (RealFamily.union Y).val y :=
    by
      change (⨆ i, A.val y ⊓ (Y i).val y) = A.val y ⊓ (⨆ i, (Y i).val y)
      rw [inf_iSup_eq]
  obtain ⟨T,t,d⟩ := set_covered_null u n (fun y => by
    rw [r]
    exact (inf_le_inf_left _ inf_le_left).trans (small y))
  refine ⟨T,t,fun y => le_trans ?_ (d y)⟩
  rw [r]
  exact le_inf inf_le_left (le_inf inf_le_right (covered y))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

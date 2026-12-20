import InfinitaryCombinatorics.InnerModel.Tables.Statements
import InfinitaryCombinatorics.InnerModel.Products.ReadLabels
import InfinitaryCombinatorics.InnerModel.Products.ReadFilter
import InfinitaryCombinatorics.InnerModel.PsiSpaces

/-! # Reading all internal finite tables and their pointwise order -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open YesMetaZFC.SetTheory.Combinatorics Invariants PCF TBE.PsiSpace.Stars
variable {X : Type} {A D : V.{0}.Domain} (e : Presents X A) (pow : V.IsPowerSetOf D A)

theorem finite_iff {Y : Type} {B : V.{0}.Domain} (p : Presents Y B) :
    Finite_d (pairs zf) naturals B ↔ Finite Y := by
  have h := p.smaller_iff (τ := ℵ₀)
  rw [ord_aleph0, Cardinal.lt_aleph0_iff_finite] at h
  exact h

def rowCode (T : Table X) : V.{0}.Domain :=
  natPresentation.mapCode (e.subsets pow) fun i => (T i : Set X)

theorem rowCode_inj : Function.Injective (rowCode e pow) := by
  intro T S eq
  have h := natPresentation.mapCode_inj (e.subsets pow) eq
  funext i
  exact Finset.coe_injective (congrFun h i)

theorem rowCode_row (T : Table X) : Row (pairs zf) naturals D (rowCode e pow T) := by
  let f := fun i => (T i : Set X)
  refine ⟨natPresentation.mapFunction (e.subsets pow) f, ?_⟩
  intro n B nb
  obtain ⟨i, rfl, rfl⟩ := (natPresentation.readEntry (e.subsets pow) (f := f)).mp nb
  exact (finite_iff (e.elements (f i))).mpr (T i).finite_toSet

theorem rowCode_read {R : V.{0}.Domain} (row : Row (pairs zf) naturals D R) :
    ∃ T, R = rowCode e pow T := by
  obtain ⟨f, rfl⟩ := natPresentation.mapCode_read (e.subsets pow) row.1
  have fin (i : ℕ) : (f i).Finite := (finite_iff (e.elements (f i))).mp
    (row.2 _ _ (natPresentation.mapEntry (e.subsets pow) f i))
  refine ⟨fun i => (fin i).toFinset, ?_⟩
  unfold rowCode
  congr 1
  funext i
  exact (fin i).coe_toFinset.symm

theorem rowLe_iff {T S : Table X} :
    RowLe (pairs zf) (rowCode e pow T) (rowCode e pow S) ↔ T ≤ S := by
  let f := fun i => (T i : Set X)
  let g := fun i => (S i : Set X)
  constructor
  · intro h i
    exact (Products.subset_iff e).mp (h _ _ _ (natPresentation.mapEntry (e.subsets pow) f i)
      (natPresentation.mapEntry (e.subsets pow) g i))
  intro h n B E nb ne
  obtain ⟨i, rfl, rfl⟩ := (natPresentation.readEntry (e.subsets pow) (f := f)).mp nb
  have eq := natPresentation.value (e.subsets pow) (f := g) ne
  rw [eq]
  exact (Products.subset_iff e).mpr (h i)

end InfinitaryCombinatorics.DoddJensen.Tables

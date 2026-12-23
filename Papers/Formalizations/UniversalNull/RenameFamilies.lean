import Formalizations.UniversalNull.ArchivedSets
import Formalizations.UniversalNull.LevelEquivalence

/-! Changing Boolean coordinates transports arbitrary real families,
including the names on which they are evaluated. The two algebras may
belong to different universes. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

universe v
variable {B : Type u} {C : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : B ≃o C) {A : RealFamily B} {t : CutTable B} {w : B}

theorem iso_sameBits (x y : ℕ → B) :
    e (sameBits x y) = sameBits (e ∘ x) (e ∘ y) := by
  simp only [sameBits,e.map_iInf,SupHomClass.map_sup,InfHomClass.map_inf,map_compl',Function.comp_apply]

def RealFamily.rename (A : RealFamily B) : RealFamily C where
  val x := e (A.val (e.symm ∘ x))
  change x y := by
    apply e.symm.le_iff_le.mp
    rw [InfHomClass.map_inf,iso_sameBits,e.symm_apply_apply,e.symm_apply_apply]
    exact A.change _ _

theorem RealFamily.rename_inv (A : RealFamily B) : (A.rename e).rename e.symm = A := by
  apply RealFamily.extensional
  intro x
  change e.symm (e (A.val (e.symm ∘ (e ∘ x)))) = _
  rw [e.symm_apply_apply,show e.symm ∘ (e ∘ x) = x from funext (fun i => e.symm_apply_apply (x i))]

theorem RealFamily.rename_union {J : Type*} (X : J → RealFamily B) :
    (RealFamily.union X).rename e = RealFamily.union (fun i => (X i).rename e) := by
  apply RealFamily.extensional
  intro x
  exact e.map_iSup (fun i => (X i).val (e.symm ∘ x))

theorem iso_hit (R : Window → B) (x : ℕ → B) :
    e (rowHit R x) = rowHit (e ∘ R) (e ∘ x) := by
  let f : CompleteLatticeHom B C := CompleteLatticeHom.OrderIso.toCompleteLatticeHom e
  unfold rowHit
  rw [e.map_iSup]
  apply iSup_congr
  intro W
  rw [InfHomClass.map_inf]
  exact congrArg (fun v => e (R W) ⊓ v) (inWindow_up f x W)

def CutTable.rename (t : CutTable B) : CutTable C := ⟨fun W q => e (t.val W q)⟩

theorem CutTable.rename_inv (t : CutTable B) : (t.rename e).rename e.symm = t := by
  cases t
  simp [CutTable.rename]

theorem CutTable.rename_valid (h : t.Valid ⊤) : (t.rename e).Valid ⊤ := by
  let f : CompleteLatticeHom B C := CompleteLatticeHom.OrderIso.toCompleteLatticeHom e
  have k : GaloisConnection e.symm f.toBoundedLatticeHom := fun _ _ => e.symm_apply_le
  filter_upwards [(residual_pull f.toBoundedLatticeHom e.symm k).eventually h] with x a _
  exact a (by simp)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

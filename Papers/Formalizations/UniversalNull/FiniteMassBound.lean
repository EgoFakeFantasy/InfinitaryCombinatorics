import Formalizations.UniversalNull.StandardFinite

/-! On finite sets the internal injection bound for the size of
a product is the literal multiplication inequality on natural numbers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

variable (U : StandardWorld.{u})

theorem StandardWorld.atMost_iff_card {A B}
    [Finite (U.elements A)] [Finite (U.elements B)] :
    U.atMost A B ↔ Nat.card (U.elements A) ≤ Nat.card (U.elements B) := by
  letI := Fintype.ofFinite (U.elements A)
  letI := Fintype.ofFinite (U.elements B)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    ← Function.Embedding.nonempty_iff_card_le]
  exact ⟨U.embedding,fun ⟨f⟩ => U.finite_bound f⟩

theorem StandardWorld.finite_product {A B}
    [Finite (U.elements A)] [Finite (U.elements B)] :
    ∃ R, U.model.IsCartesianProduct U.pairing R A B ∧
      Nonempty (U.elements R ≃ (U.elements A × U.elements B)) := by
  choose p k using fun i : U.elements A × U.elements B =>
    U.pairing.total i.1.val i.2.val
  obtain ⟨R,h⟩ := U.finite_set p
  refine ⟨R,fun z => (h z).trans ?_,?_⟩
  · refine ⟨fun ⟨i,e⟩ => ⟨_,i.1.property,_,i.2.property,e.symm ▸ k i⟩,?_⟩
    rintro ⟨x,m,y,n,l⟩
    exact ⟨(⟨x,m⟩,⟨y,n⟩),kpair_unique_l U.model U.extensional l (k (⟨x,m⟩,⟨y,n⟩))⟩
  let f (i : U.elements A × U.elements B) : U.elements R :=
    ⟨p i,(h _).mpr ⟨i,rfl⟩⟩
  refine ⟨(Equiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro i j e
    have eq : p i = p j := congrArg Subtype.val e
    have m := k i
    rw [eq] at m
    obtain ⟨l,r⟩ := kpair_injective_l _ m (k j)
    exact Prod.ext (Subtype.ext l) (Subtype.ext r)
  intro z
  obtain ⟨i,e⟩ := (h _).mp z.property
  exact ⟨i,Subtype.ext e.symm⟩

theorem StandardWorld.upper_count {D A B}
    [Finite (U.elements D)] [Finite (U.elements A)] [Finite (U.elements B)] :
    CantorMass.Upper_d U.pairing D A B ↔
      Nat.card (U.elements D) * Nat.card (U.elements A) ≤ Nat.card (U.elements B) := by
  obtain ⟨R,h,⟨e⟩⟩ := U.finite_product (A := D) (B := A)
  letI : Finite (U.elements R) := Finite.of_injective e e.injective
  rw [← Nat.card_prod,← Nat.card_congr e,← U.atMost_iff_card]
  exact ⟨fun m => CantorMass.up U.zfc m h,fun m => ⟨R,h,m⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.CHBracket.HostClosure
import Formalizations.CHBracket.HereditaryHost

/-!
# A small elementary submodel in an arbitrarily large successor host

The trace operation is external and takes values in the host by
hereditary size. Closure under it gives weak amenability for every
family belonging to the submodel, regardless of size.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Reflection
variable {θ : Cardinal.{0}} (l : ℵ₀ ≤ θ)

theorem host_closed : (host l).omegaClosed := by
  intro f h
  refine (carrier_iff l).mpr (light_sequence l (mk_nat.trans_le l) fun n => ?_)
  have t : Ordinal.toZFSet n ∈ K θ := Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.natCast_lt_omega0 n).trans_le (omega0_le_ord.mpr l))
  exact ((light_k l).down t).pair l ((carrier_iff l).mp (h n))

theorem host_small {x A : Z} (a : A ∈ (host l).U) (p : x ⊆ A) : x ∈ (host l).U :=
  (carrier_iff l).mpr (((carrier_iff l).mp a).sub l p)

variable (m : MeasureAt κ)
include m

theorem select_part {V : World} (k : K κ ∈ V.U) (c : V.omegaClosed)
    {x : Z} (p : x ∈ V.U) (F : Set (Set (Stage κ)))
    (t : ∀ B ∈ V.U, filteredPart F B ∈ V.U) :
    ∃ M : Part V, M.X.card = κ ∧ M.Indexed κ ∧ x ∈ M.X ∧ M.closed ∧
      ∀ B ∈ M.X, filteredPart F B ∈ M.X := by
  let I := fun i : Stage κ => (⟨idx i,World.down k (entry i)⟩ : ↥V.U)
  let L := ({(⟨x,p⟩ : ↥V.U)} ∪ {⟨_,k⟩}) ∪ Set.range I
  have a : Fits κ L := Fits.plus m.unc.le
    (Fits.plus m.unc.le (Fits.single m.unc.le _) (Fits.single m.unc.le _))
    (Fits.lift_range (mk_ord_toType κ).le I)
  let g := fun B : ↥V.U => (⟨_,t _ B.property⟩ : ↥V.U)
  let d := fun f : ℕ → ↥V.U => (⟨_,c (fun i => (f i).val) (fun i => (f i).property)⟩ : ↥V.U)
  obtain ⟨s,q,b,w,u,v⟩ := LocalClosure.obtain_closed m (witnessOps V) L g d a
  have z : (⟨x,p⟩ : ↥V.U) ∈ s := b (.inl (.inl rfl))
  let M := (fromClosure ⟨_,z⟩ w).part
  have j : M.Indexed κ := by
    refine ⟨(at_val (V := V) (s := s) (x := ⟨_,k⟩)).mpr (b (.inl (.inr rfl))),fun i => ?_⟩
    exact (at_val (s := s) (x := I i)).mpr (b (.inr ⟨i,rfl⟩))
  refine ⟨M,le_antisymm (realize_size q) ?_,j,at_val.mpr z,?_,?_⟩
  · have inc : K κ ⊆ M.X := by
      intro y a
      obtain ⟨i,rfl⟩ := entries.mp a
      exact j.elements i
    have l := ZFSet.card_mono inc
    rwa [K,Ordinal.card_toZFSet,card_ord] at l
  · intro f h
    let e := fun i => (⟨_,M.subset (h i)⟩ : ↥V.U)
    exact at_val.mpr (v e (fun i => (at_val (s := s) (x := e i)).mp (h i)))
  intro B h
  let a : ↥V.U := ⟨B,M.subset h⟩
  exact at_val.mpr (u a ((at_val (s := s) (x := a)).mp h))

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

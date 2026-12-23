import Formalizations.UniversalNull.CanonicalOmega

/-! The entire internal power set of omega. Equality of two bit
arrays in the full name hierarchy has exactly the Boolean value
used by the forcing construction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

def bitSet (x : ℕ → B) := printRows checkNat x

def bitArray (t : Name B) (i : ℕ) := Name.mem (checkNat i) t

def powerName (B : Type u) [CompleteBooleanAlgebra B] : Name B := Boolean.family bitSet

theorem bitArray_bitSet (x : ℕ → B) : bitArray (bitSet x) = x :=
  funext fun i => (checkNat_separated B).row x i

theorem bitSet_mem (x : ℕ → B) (i : ℕ) :
    Name.mem (checkNat i) (bitSet x) = x i := congrFun (bitArray_bitSet x) i

theorem bitSet_eq (x y : ℕ → B) :
    Name.eqv (bitSet x) (bitSet y) = sameBits x y := by
  apply le_antisymm
  · apply le_sameBits.mpr
    intro i
    apply le_antisymm
    · apply le_inf inf_le_left
      rw [← bitSet_mem x i,← bitSet_mem y i]
      exact Name.mem_right _ _ _
    apply le_inf inf_le_left
    rw [← bitSet_mem x i,← bitSet_mem y i,Name.symm]
    exact Name.mem_right _ _ _
  have h := le_sameBits.mp (le_refl (sameBits x y))
  rw [bitSet,bitSet,printRows,printRows,Name.eqv_mk]
  apply le_inf
  · refine le_iInf fun i => le_himp_iff.mpr ?_
    change sameBits x y ⊓ x i.down ≤ Name.mem (checkNat i.down) (bitSet y)
    rw [bitSet_mem,h]
    exact inf_le_right
  refine le_iInf fun i => le_himp_iff.mpr ?_
  change sameBits x y ⊓ y i.down ≤
    ⨆ j : ULift.{u} ℕ, x j.down ⊓ Name.eqv (checkNat j.down) (checkNat i.down)
  rw [← h]
  exact le_iSup_of_le i (by simp)

theorem Visible.sub (x y : Name B) :
    Visible (fun U => U.model.MemberSubset (U.proj x) (U.proj y)) :=
  ⟨_,fun U => (U.subset x y).symm⟩

variable (U : Viewer B)

theorem Viewer.bitSet_sub (x : ℕ → B) :
    U.model.MemberSubset (U.proj (bitSet x)) (U.proj omegaPacket) := by
  intro a
  obtain ⟨t,rfl⟩ := U.onto a
  rw [U.mem,U.mem,omegaPacket,packet,Boolean.mem_family]
  exact fun h => U.mono h (iSup_mono fun _ => inf_le_right)

theorem Viewer.as_bitSet (x : Name B)
    (hs : U.model.MemberSubset (U.proj x) (U.proj omegaPacket)) :
    U.proj x = U.proj (bitSet (bitArray x)) := by
  have incl (a b : Name B) (sub : U.model.MemberSubset (U.proj a) (U.proj omegaPacket))
      (e : bitArray a = bitArray b) : U.model.MemberSubset (U.proj a) (U.proj b) := by
    have r := packet_all checkNat (p := fun m => Name.mem m a ⇨ Name.mem m b)
      (R := fun V m => V.model.mem m (V.proj a) → V.model.mem m (V.proj b))
      (fun m => (Reads.mem m a).imp (Reads.mem m b))
    have all : U.holds (⨅ n, bitArray a n ⇨ bitArray b n) := by simp [e]
    exact fun m hm => (r U).mp all m (sub m hm) hm
  exact U.extensional.eq_of_same_members _ _ fun a =>
    ⟨incl x _ hs (bitArray_bitSet _).symm a,
      incl _ x (U.bitSet_sub _) (bitArray_bitSet _) a⟩

theorem Viewer.powerName_power :
    U.model.IsPowerSetOf (U.proj (powerName B)) (U.proj omegaPacket) := by
  have inc : Under (⊤ : B) (fun V => ∀ x, V.model.mem x (V.proj (powerName B)) →
      V.model.MemberSubset x (V.proj omegaPacket)) := by
    apply (under_family bitSet
      (R := fun V x => V.model.MemberSubset x (V.proj omegaPacket))
      (fun x => Visible.sub x _)).mpr
    exact fun x V _ => V.bitSet_sub x
  intro x
  refine ⟨inc U U.top x,fun h => ?_⟩
  obtain ⟨y,rfl⟩ := U.onto x
  rw [U.as_bitSet y h]
  exact U.in_family bitSet _

theorem Viewer.all_bitSets {x : U.model.Domain}
    (h : U.model.mem x (U.proj (powerName B))) :
    ∃ t, x = U.proj (bitSet t) := by
  obtain ⟨y,rfl⟩ := U.onto x
  exact ⟨_,U.as_bitSet y ((U.powerName_power _).mp h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

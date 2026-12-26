import InfinitaryCombinatorics.Constructible.Ordinals
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! # Reading ordinal addition and multiplication

The only hypothesis on the coding is that all members of a coded
ordinal are the codes of the smaller ordinals. The induction is on
the supplied native right argument, never on the model's membership.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory
open InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open Ordinal
universe u v
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)

theorem ordinal_add (α β : Ordinal.{u}) :
    M.IsOrdinalAddition (pairs E.zf) (E.val (α + β)) (E.val α) (E.val β) := by
  induction β using WellFoundedLT.induction with | ind β ih
  obtain ⟨b,add,_⟩ := ZF.ordinalAddition_existsUnique E.zf (pairs E.zf) (E.val α) (E.ordinal β)
  suffices b = E.val (α + β) from this ▸ add
  apply E.zf.1.eq_of_same_members
  intro x
  rw [ZF.ordinalAddition_mem_iff E.zf (pairs E.zf) (E.ordinal β) add,E.members (α + β)]
  constructor
  · rintro (m | ⟨i,ib,ai⟩)
    · obtain ⟨γ,ga,rfl⟩ := (E.members α _).mp m
      exact ⟨γ,ga.trans_le (le_add_of_nonneg_right (show (0 : Ordinal) ≤ β from bot_le)),rfl⟩
    obtain ⟨δ,db,rfl⟩ := (E.members β _).mp ib
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique E.zf (pairs E.zf) (E.val α) (E.ordinal δ)
    exact ⟨α + δ,(add_lt_add_iff_left α).mpr db,(unique _ ai).trans (unique _ (ih δ db)).symm⟩
  rintro ⟨γ,lt,rfl⟩
  rcases lt_or_ge γ α with h | h
  · exact .inl (E.into h)
  have db := (Ordinal.sub_lt_of_le h).mpr lt
  have sum := ih (γ - α) db
  rw [Ordinal.add_sub_cancel_of_le h] at sum
  exact .inr ⟨_,E.into db,sum⟩

theorem ordinal_mul (α β : Ordinal.{u}) :
    M.IsOrdinalMultiplication (pairs E.zf) (E.val (α * β)) (E.val α) (E.val β) := by
  induction β using WellFoundedLT.induction with | ind β ih
  obtain ⟨b,mul,_⟩ := ZF.ordinalMultiplication_existsUnique E.zf (pairs E.zf)
    (E.val α) (E.ordinal β)
  suffices b = E.val (α * β) from this ▸ mul
  apply E.zf.1.eq_of_same_members
  intro x
  rw [ZF.ordinalMultiplication_mem_iff E.zf (pairs E.zf) (E.ordinal α) (E.ordinal β) mul,
    E.members (α * β)]
  constructor
  · rintro ⟨i,ib,y,prod,z,za,add⟩
    obtain ⟨δ,db,rfl⟩ := (E.members β _).mp ib
    obtain ⟨r,ra,rfl⟩ := (E.members α _).mp za
    obtain ⟨_,_,unique⟩ := ZF.ordinalMultiplication_existsUnique E.zf (pairs E.zf)
      (E.val α) (E.ordinal δ)
    have e := (unique _ prod).trans (unique _ (ih δ db)).symm
    subst y
    obtain ⟨_,_,one⟩ := ZF.ordinalAddition_existsUnique E.zf (pairs E.zf)
      (E.val (α * δ)) (E.ordinal r)
    exact ⟨α * δ + r,Ordinal.lt_mul_iff.mpr ⟨δ,db,r,ra,rfl⟩,
      (one _ add).trans (one _ (ordinal_add E _ _)).symm⟩
  rintro ⟨γ,lt,rfl⟩
  obtain ⟨δ,db,r,ra,rfl⟩ := Ordinal.lt_mul_iff.mp lt
  exact ⟨_,E.into db,_,ih δ db,_,E.into ra,ordinal_add E _ _⟩

end InfinitaryCombinatorics.DoddJensen.Guessing

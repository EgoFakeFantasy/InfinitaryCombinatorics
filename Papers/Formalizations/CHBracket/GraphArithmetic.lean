import Formalizations.CHBracket.GraphStatements
import Formalizations.CHBracket.ExactCounterexample
import Formalizations.CHBracket.GraphFinite

/-!
# The arithmetic in the missed residue class

Compute ordinal addition and multiplication on the graph codes of
natural numbers, then identify the dividend with the ordinary natural
number 3q + r.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
namespace Modulo
open YesMetaZFC.SetTheory.Internal

abbrev num (n : ℕ) := natPresentation.code n

theorem ord (n : ℕ) : V.IsOrdinal (num n) :=
  (ordinals.omega.isOrdinal (ZF.modelsKP zf)).mem (natPresentation.point n)

theorem zero (x) : ¬ V.mem x (num 0) := by
  intro h
  obtain ⟨i,_⟩ := ((palette 0).mem _).mp h
  exact Fin.elim0 i

theorem succ (n : ℕ) : V.SuccessorOf (num (n+1)) (num n) := by
  intro x
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := ((palette (n+1)).mem _).mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with l|e
    · exact .inl (nat_lt.mpr l)
    exact .inr (by change V.SameMembers (num i.val) (num n); rw [e]; intro; rfl)
  rintro (h|h)
  · exact (ord (n+1)).transitive _ (nat_lt.mpr (Nat.lt_succ_self n)) _ h
  have eq : x = num n := zf.1.eq_of_same_members _ _ h
  exact eq.symm ▸ nat_lt.mpr (Nat.lt_succ_self n)

theorem digit (n : ℕ) : Num_d n (num n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact ⟨_,ih,succ n⟩

theorem sum (a b : ℕ) : V.IsOrdinalAddition I (num (a+b)) (num a) (num b) := by
  induction b with
  | zero => exact (ZF.ordinalAddition_zero_iff zf I zero).mpr rfl
  | succ b ih =>
    exact (ZF.ordinalAddition_successor_iff zf I (ord b) (succ b)).mpr ⟨_,ih,succ (a+b)⟩

theorem product (a b : ℕ) : V.IsOrdinalMultiplication I (num (a*b)) (num a) (num b) := by
  induction b with
  | zero => exact (ZF.ordinalMultiplication_zero_iff zf I (ord a) zero).mpr zero
  | succ b ih =>
    rw [Nat.mul_succ]
    exact (ZF.ordinalMultiplication_successor_iff zf I (ord a) (ord b) (succ b)).mpr
      ⟨_,ih,sum (a*b) a⟩

theorem divide (q : ℕ) (r : Fin 3) (n : V.{0}.Domain) :
    V.IsOrdinalDivision I n (num 3) (num q) (num r.val) ↔ n = num (3*q+r.val) := by
  constructor
  · rintro ⟨_,_,p,hp,hn⟩
    obtain ⟨_,_,h⟩ := ZF.ordinalMultiplication_existsUnique zf I (num 3) (ord q)
    obtain rfl := (h _ hp).trans (h _ (product 3 q)).symm
    obtain ⟨_,_,k⟩ := ZF.ordinalAddition_existsUnique zf I (num (3*q)) (ord r.val)
    exact (k _ hn).trans (k _ (sum (3*q) r.val)).symm
  rintro rfl
  exact ⟨ord q,nat_lt.mpr r.isLt,_,product 3 q,sum (3*q) r.val⟩

end Modulo

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
